module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahao Zhang, Christian Moya, Guang Lin,
   "An Energy-Based Self-Adaptive Learning Rate for Stochastic Gradient Descent: Enhancing
   Unconstrained Optimization with VAV method", arXiv:2411.06573 (v1),
   https://arxiv.org/abs/2411.06573. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2411_06573.SurrogateStageOne

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage I Expected Weighted Gradient-Norm Bound for SG-SAV

Formalization of the Stage I weighted gradient-norm sum bound
(`\eqref{eq:SG-SAV-recursive-bound-2}`, lines 518–542 of `arXiv:2411.06573v1`) for the Stochastic
Gradient Scalar Auxiliary Variable (SG-SAV) algorithm of Zhang, Moya, and Lin.

## Main declarations

* `Papers.«arxiv-2411.06573».sgSavConvCF`, `Papers.«arxiv-2411.06573».sgSavConvCF_pos`:
  convergence constant `C_F` and its strict positivity.
* `Papers.«arxiv-2411.06573».sgSav_sum_weighted_grad_norm_sq_le`:
  Stage I weighted gradient norm sum bound `\eqref{eq:SG-SAV-recursive-bound-2}` with the
  repaired variance cross-term `(γ / √a) * √(B * T) * σ₀` and `B ^ 2 / a` factor in `D`.
* `Papers.«arxiv-2411.06573».sgSav_sum_weighted_grad_norm_sq_le_of_bounded_stochGrad`:
  bounded-stochastic-gradient refinement (`‖gEval x z‖ ≤ γ`), eliminating the cross-term.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2411.06573v1`):

* Stage I bounds on `C`, `D`, `E` and `\eqref{eq:SG-SAV-recursive-bound-2}` (lines 518–542):
  `sgSavConvCF`, `sgSav_sum_weighted_grad_norm_sq_le`,
  `sgSav_sum_weighted_grad_norm_sq_le_of_bounded_stochGrad`.
-/

@[expose] public section

namespace Papers.arxiv_2411_06573

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Stage I weighted gradient norm sum bound (`\eqref{eq:SG-SAV-recursive-bound-2}`) -/

section StageIExpected

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

private theorem integrable_finset_sum_real {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_real {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_sum_mul_le_sqrt_mul_sqrt {ι : Type*}
    {μ : Measure Ω}
    (s : Finset ι) (u v : ι → Ω → ℝ)
    (hu2 : ∀ i ∈ s, Integrable (fun ω ↦ u i ω ^ 2) μ)
    (hv2 : ∀ i ∈ s, Integrable (fun ω ↦ v i ω ^ 2) μ)
    (huv : ∀ i ∈ s, Integrable (fun ω ↦ u i ω * v i ω) μ) :
    ∫ ω, (∑ i ∈ s, u i ω * v i ω) ∂μ ≤
      Real.sqrt (∫ ω, (∑ i ∈ s, u i ω ^ 2) ∂μ) *
        Real.sqrt (∫ ω, (∑ i ∈ s, v i ω ^ 2) ∂μ) := by
  set I := ∫ ω, (∑ i ∈ s, u i ω * v i ω) ∂μ
  set U := ∫ ω, (∑ i ∈ s, u i ω ^ 2) ∂μ
  set V := ∫ ω, (∑ i ∈ s, v i ω ^ 2) ∂μ
  have hU_nn : 0 ≤ U := integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hV_nn : 0 ≤ V := integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hInt_uv : Integrable (fun ω ↦ ∑ i ∈ s, u i ω * v i ω) μ := integrable_finset_sum_real s _ huv
  have hInt_u2 : Integrable (fun ω ↦ ∑ i ∈ s, u i ω ^ 2) μ := integrable_finset_sum_real s _ hu2
  have hInt_v2 : Integrable (fun ω ↦ ∑ i ∈ s, v i ω ^ 2) μ := integrable_finset_sum_real s _ hv2
  have hamgm : ∀ {α : ℝ}, 0 < α → 2 * I ≤ α * U + α⁻¹ * V := by
    intro α hα
    have hpt : ∀ ω, 2 * (∑ i ∈ s, u i ω * v i ω) ≤
        α * (∑ i ∈ s, u i ω ^ 2) + α⁻¹ * (∑ i ∈ s, v i ω ^ 2) := by
      intro ω
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : 0 ≤ (Real.sqrt α * u i ω - (Real.sqrt α)⁻¹ * v i ω) ^ 2 := sq_nonneg _
      have ha1 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
      have ha2 : (Real.sqrt α)⁻¹ ^ 2 = α⁻¹ := by rw [inv_pow, ha1]
      have ha3 : Real.sqrt α * (Real.sqrt α)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.2 hα).ne'
      have hexp : (Real.sqrt α * u i ω - (Real.sqrt α)⁻¹ * v i ω) ^ 2 =
          Real.sqrt α ^ 2 * u i ω ^ 2 -
            2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * (u i ω * v i ω) +
            (Real.sqrt α)⁻¹ ^ 2 * v i ω ^ 2 := by ring
      rw [hexp, ha1, ha2, ha3] at hsq
      linarith
    have hint := integral_mono (hInt_uv.const_mul 2)
      ((hInt_u2.const_mul α).add (hInt_v2.const_mul α⁻¹)) hpt
    dsimp only [Pi.add_apply] at hint
    have hint1 := integral_add (hInt_u2.const_mul α) (hInt_v2.const_mul α⁻¹)
    rw [integral_const_mul, integral_const_mul] at hint1
    rw [integral_const_mul] at hint
    linarith
  rcases hU_nn.eq_or_lt with hU0 | hUpos
  · have hI_le : I ≤ 0 := by
      by_contra! hIpos
      obtain ⟨n, hn⟩ := exists_nat_gt (V / (2 * I))
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 := hamgm hn1
      rw [← hU0, mul_zero, zero_add] at h1
      have h2 : V < 2 * I * ((n : ℝ) + 1) := by rw [div_lt_iff₀ (by linarith)] at hn; linarith
      have h3 : ((n : ℝ) + 1)⁻¹ * V < 2 * I := by rw [inv_mul_lt_iff₀ hn1]; linarith
      linarith
    rw [← hU0, Real.sqrt_zero, zero_mul]; exact hI_le
  · rcases hV_nn.eq_or_lt with hV0 | hVpos
    · have hI_le : I ≤ 0 := by
        by_contra! hIpos
        obtain ⟨n, hn⟩ := exists_nat_gt (U / (2 * I))
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1 := hamgm (inv_pos.2 hn1)
        rw [← hV0, mul_zero, add_zero] at h1
        have h2 : U < 2 * I * ((n : ℝ) + 1) := by rw [div_lt_iff₀ (by linarith)] at hn; linarith
        have h3 : ((n : ℝ) + 1)⁻¹ * U < 2 * I := by rw [inv_mul_lt_iff₀ hn1]; linarith
        linarith
      rw [← hV0, Real.sqrt_zero, mul_zero]; exact hI_le
    · set α := Real.sqrt V / Real.sqrt U
      have hα : 0 < α := div_pos (Real.sqrt_pos.2 hVpos) (Real.sqrt_pos.2 hUpos)
      have h1 := hamgm hα
      have hsqU : Real.sqrt U ^ 2 = U := Real.sq_sqrt hUpos.le
      have hsqV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hVpos.le
      have hneU : Real.sqrt U ≠ 0 := (Real.sqrt_pos.2 hUpos).ne'
      have hneV : Real.sqrt V ≠ 0 := (Real.sqrt_pos.2 hVpos).ne'
      have hid : α * U + α⁻¹ * V = 2 * (Real.sqrt U * Real.sqrt V) := by
        simp only [α, inv_div]; field_simp [hneU, hneV]; nlinarith
      linarith

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem expected_r_zero_sq_and_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η c a B : ℝ} (ha : 0 < a) (x₀ : E) (f : E → ℝ) (fEval : E → Ξ → ℝ)
    (gEval : E → Ξ → E) (hfEval : Measurable (Function.uncurry fEval))
    (hfa : ∀ x z, a ≤ fEval x z + c) (hfB : ∀ x z, fEval x z + c ≤ B)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t))
    (hfUnbiased : ∀ t x, ∫ ω, fEval x (ξ t ω) ∂μ = f x) :
    (∫ ω, sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) 0 ^ 2 ∂μ = f x₀ + c) ∧
    (∫ ω, sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) 0 ∂μ ≤ Real.sqrt (f x₀ + c)) := by
  have hf0_meas : Measurable (fun ω ↦ fEval x₀ (ξ 0 ω) + c) :=
    (hfEval.comp (measurable_const.prodMk (hξ 0))).add measurable_const
  have hf0_int : Integrable (fun ω ↦ fEval x₀ (ξ 0 ω) + c) μ := by
    refine Integrable.of_bound hf0_meas.aestronglyMeasurable (max |a| |B|)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hfa x₀ (ξ 0 ω); have h2 := hfB x₀ (ξ 0 ω)
    have h3 := neg_abs_le a; have h4 := le_abs_self B
    have h5 : |a| ≤ max |a| |B| := le_max_left _ _
    have h6 : |B| ≤ max |a| |B| := le_max_right _ _
    constructor <;> linarith
  have hr0_sq : ∀ ω, sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) 0 ^ 2 = fEval x₀ (ξ 0 ω) + c := fun ω ↦ by
    rw [sgSavTrajR_zero]; exact Real.sq_sqrt (ha.trans_le (hfa x₀ (ξ 0 ω))).le
  have hexp_sq : ∫ ω, sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) 0 ^ 2 ∂μ = f x₀ + c := by
    simp_rw [hr0_sq]
    have hf_sub_int : Integrable (fun ω ↦ fEval x₀ (ξ 0 ω)) μ := by
      convert hf0_int.sub (integrable_const c) using 1
      ext ω; simp
    rw [integral_add hf_sub_int (integrable_const c), hfUnbiased 0 x₀, integral_const]
    simp
  refine ⟨hexp_sq, ?_⟩
  have hr0_meas : Measurable (fun ω ↦ sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) 0) := by
    simpa [sgSavTrajR_zero] using hf0_meas.sqrt
  have hr0_sq_int : Integrable (fun ω ↦ sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) 0 ^ 2) μ := by
    simpa only [hr0_sq] using hf0_int
  have hr0_int : Integrable (fun ω ↦ sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) 0) μ := by
    refine ((integrable_const (1 : ℝ)).add hr0_sq_int).mono'
      hr0_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    simp only [sgSavTrajR_zero]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sqrt_nonneg (fEval x₀ (ξ 0 ω) + c)]
  have hcs := integral_sum_mul_le_sqrt_mul_sqrt ({0} : Finset ℕ) (fun _ _ ↦ (1 : ℝ))
    (fun _ ω ↦ sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) 0)
    (fun _ _ ↦ integrable_const _) (fun _ _ ↦ hr0_sq_int)
    (fun _ _ ↦ by simpa using hr0_int)
  simp only [Finset.sum_singleton, one_mul, one_pow, integral_const, probReal_univ,
    smul_eq_mul, mul_one, Real.sqrt_one, hexp_sq] at hcs
  exact hcs

/-- **Convergence constant `C_F`** (Theorem 4.2 `\label{thm:SG-SAV-convergence-main}` and
Theorem A.3 `\label{thm:SG-SAV-convergence}`), incorporating the variance cross-term
`(γ / √a) * √(B * T) * σ₀` and the `B ^ 2 / a` factor in the `D` term. -/
noncomputable def sgSavConvCF (η c a B γ σ₀ L f₀ fStar : ℝ) (T : ℕ) : ℝ :=
  (f₀ - fStar) / η +
    (γ ^ 2 / Real.sqrt a) * Real.sqrt (f₀ + c) +
    (γ / Real.sqrt a) * Real.sqrt (B * T) * σ₀ +
    4 * Real.sqrt (f₀ + c) * B / (η * Real.sqrt a) +
    (2 / Real.sqrt a) * Real.sqrt T * σ₀ *
      Real.sqrt (2 * (f₀ + c) * B ^ 2 / (a * η)) +
    L * (f₀ + c) * B / a

/-- Strict positivity `0 < sgSavConvCF η c a B γ σ₀ L f₀ fStar T` on the intended domain. -/
theorem sgSavConvCF_pos {η c a B γ σ₀ L f₀ fStar : ℝ} (hη : 0 < η) (ha : 0 < a)
    (hf₀ : a ≤ f₀ + c) (hB : a ≤ B) (hfStar : fStar ≤ f₀) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ₀)
    (hL : 0 ≤ L) (T : ℕ) :
    0 < sgSavConvCF η c a B γ σ₀ L f₀ fStar T := by
  unfold sgSavConvCF
  have hBpos : 0 < B := ha.trans_le hB
  have hf₀pos : 0 < f₀ + c := ha.trans_le hf₀
  have h1 : 0 ≤ (f₀ - fStar) / η := div_nonneg (sub_nonneg.2 hfStar) hη.le
  have h2 : 0 ≤ (γ ^ 2 / Real.sqrt a) * Real.sqrt (f₀ + c) := by positivity
  have h3 : 0 ≤ (γ / Real.sqrt a) * Real.sqrt (B * T) * σ₀ := by positivity
  have h4 : 0 < 4 * Real.sqrt (f₀ + c) * B / (η * Real.sqrt a) := by positivity
  have h5 : 0 ≤ (2 / Real.sqrt a) * Real.sqrt T * σ₀ *
      Real.sqrt (2 * (f₀ + c) * B ^ 2 / (a * η)) := by positivity
  have h6 : 0 ≤ L * (f₀ + c) * B / a := by positivity
  linarith

omit [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem nonempty_of_isProbabilityMeasure {μ : Measure Ω} [IsProbabilityMeasure μ] :
    Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hm := measure_univ (μ := μ)
  rw [Set.univ_eq_empty_iff.2 h, measure_empty] at hm
  exact zero_ne_one hm

omit [CompleteSpace E] in
private theorem integrable_f_traj' {μ : Measure Ω} [IsProbabilityMeasure μ] {η c a B γ L fStar : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hγ : 0 ≤ γ) (x₀ : E) (f : E → ℝ) (gradF : E → E)
    (fEval : E → Ξ → ℝ) (gEval : E → Ξ → E)
    (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval))
    (hfa : ∀ x z, a ≤ fEval x z + c) (hfB : ∀ x z, fEval x z + c ≤ B)
    (hfStar : ∀ x, fStar ≤ f x) (hgrad : ∀ x, ‖gradF x‖ ^ 2 ≤ γ ^ 2)
    (hfSmooth : TauCeti.HasLipschitzGrad L f gradF)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t)) (t : ℕ) :
    Integrable (fun ω ↦ f (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) t)) μ := by
  have hx_meas := (measurable_sgSavTrajX_and_surrogateRho η c x₀ fEval gEval hfEval hgEval hξ t).1
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (μ := μ)
  have hBnn : 0 ≤ B := (ha.trans_le (hfa x₀ (ξ 0 ω₀))).le.trans (hfB x₀ (ξ 0 ω₀))
  have hgrad_norm : ∀ x, ‖gradF x‖ ≤ γ := fun x ↦ by
    have hsq := hgrad x; nlinarith [norm_nonneg (gradF x)]
  let M : ℝ := |fStar| + |f x₀| + γ * Real.sqrt ((t : ℝ) * (t * η * B)) +
    L / 2 * ((t : ℝ) * (t * η * B))
  refine Integrable.of_bound (hfSmooth.continuous.measurable.comp hx_meas).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  set xTraj : ℕ → E := sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω))
  set rTraj : ℕ → ℝ := sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω))
  have hlow : fStar ≤ f (xTraj t) := hfStar _
  have hstep_sum := sum_sgSav_step_norm_sq_le hη x₀ (fun s x ↦ fEval x (ξ s ω))
    (fun s x ↦ gEval x (ξ s ω)) (fun _ x ↦ ha.trans_le (hfa x _)) t
  have hr0_sq : rTraj 0 ^ 2 ≤ B := by
    rw [show rTraj 0 = Real.sqrt (fEval x₀ (ξ 0 ω) + c) from rfl,
      Real.sq_sqrt (ha.trans_le (hfa x₀ (ξ 0 ω))).le]
    exact hfB x₀ (ξ 0 ω)
  change (∑ s ∈ Finset.range t, ‖xTraj (s + 1) - xTraj s‖ ^ 2) ≤
    η * (rTraj 0 ^ 2 - rTraj t ^ 2) at hstep_sum
  have hsum_sq_le : (∑ s ∈ Finset.range t, ‖xTraj (s + 1) - xTraj s‖ ^ 2) ≤ (t : ℝ) * η * B := by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp
    · have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht_pos
      have h1 : (∑ s ∈ Finset.range t, ‖xTraj (s + 1) - xTraj s‖ ^ 2) ≤ η * B := by
        nlinarith [sq_nonneg (rTraj t)]
      exact h1.trans (by nlinarith [mul_nonneg hη.le hBnn])
  have htele_x : ∀ n, xTraj n - x₀ = ∑ s ∈ Finset.range n, (xTraj (s + 1) - xTraj s) := fun n ↦ by
    induction n with
    | zero => simp [xTraj]
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; abel
  have hcs_seq : ∀ n, (∑ s ∈ Finset.range n, ‖xTraj (s + 1) - xTraj s‖) ^ 2 ≤
      (n : ℝ) * ∑ s ∈ Finset.range n, ‖xTraj (s + 1) - xTraj s‖ ^ 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
      have h2ab : 2 * (∑ s ∈ Finset.range n, ‖xTraj (s + 1) - xTraj s‖) *
          ‖xTraj (n + 1) - xTraj n‖ ≤
          ∑ s ∈ Finset.range n, (‖xTraj (s + 1) - xTraj s‖ ^ 2 +
            ‖xTraj (n + 1) - xTraj n‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        nlinarith [sq_nonneg (‖xTraj (s + 1) - xTraj s‖ - ‖xTraj (n + 1) - xTraj n‖)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2ab
      nlinarith
  have hdx_sq : ‖xTraj t - x₀‖ ^ 2 ≤ (t : ℝ) * (t * η * B) := by
    rw [htele_x t]
    have hcs := hcs_seq t
    have hnorm_sq : ‖∑ s ∈ Finset.range t, (xTraj (s + 1) - xTraj s)‖ ^ 2 ≤
        (∑ s ∈ Finset.range t, ‖xTraj (s + 1) - xTraj s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hdx_le : ‖xTraj t - x₀‖ ≤ Real.sqrt ((t : ℝ) * (t * η * B)) := by
    have h1 : ‖xTraj t - x₀‖ ^ 2 ≤ Real.sqrt ((t : ℝ) * (t * η * B)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact hdx_sq
    nlinarith [norm_nonneg (xTraj t - x₀), Real.sqrt_nonneg ((t : ℝ) * (t * η * B))]
  have hquad := hfSmooth.apply_le_add_inner_add_div_norm_sq x₀ (xTraj t)
  have hcs0 : ⟪gradF x₀, xTraj t - x₀⟫ ≤ γ * Real.sqrt ((t : ℝ) * (t * η * B)) :=
    (real_inner_le_norm _ _).trans (mul_le_mul (hgrad_norm x₀) hdx_le (norm_nonneg _) hγ)
  have hL_term : L / 2 * ‖xTraj t - x₀‖ ^ 2 ≤ L / 2 * ((t : ℝ) * (t * η * B)) :=
    mul_le_mul_of_nonneg_left hdx_sq (div_nonneg hfSmooth.nonneg zero_le_two)
  have hquad' : f (xTraj t) ≤ f x₀ + γ * Real.sqrt ((t : ℝ) * (t * η * B)) +
      L / 2 * ((t : ℝ) * (t * η * B)) := by linarith
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [M]
  have h1 := neg_abs_le fStar; have h1' := abs_nonneg fStar
  have h2 := le_abs_self (f x₀); have h2' := abs_nonneg (f x₀)
  have h3 : 0 ≤ γ * Real.sqrt ((t : ℝ) * (t * η * B)) := by positivity
  have h4 : 0 ≤ L / 2 * ((t : ℝ) * (t * η * B)) :=
    mul_nonneg (div_nonneg hfSmooth.nonneg zero_le_two) (by positivity)
  constructor <;> linarith

omit [CompleteSpace E] in
private theorem sgSav_stochTraj_meas_and_bounds {η c a B : ℝ}
    (hη : 0 < η) (ha : 0 < a) (x₀ : E) (fEval : E → Ξ → ℝ) (gEval : E → Ξ → E)
    (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval))
    (hfa : ∀ x z, a ≤ fEval x z + c) (hfB : ∀ x z, fEval x z + c ≤ B)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t)) :
    (∀ t, Measurable (fun ω ↦
      sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t)) ∧
    (∀ t, Measurable (fun ω ↦
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t)) ∧
    (∀ t, Measurable (fun ω ↦
      sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t)) ∧
    (∀ t, Measurable (fun ω ↦
      gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω))) ∧
    (∀ t ω, 0 ≤ sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t ∧
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t ≤
        Real.sqrt B) ∧
    (∀ t ω, 0 ≤ sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) t ∧
      sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) t ≤ Real.sqrt B / Real.sqrt a) := by
  have hx : ∀ t, Measurable (fun ω ↦
      sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t) := fun t ↦
    (measurable_sgSavTrajX_and_surrogateRho η c x₀ fEval gEval hfEval hgEval hξ t).1
  have hr : ∀ t, Measurable (fun ω ↦
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t) := fun t ↦
    measurable_sgSavTrajR η c x₀ fEval gEval hfEval hgEval hξ t
  have hρ : ∀ t, Measurable (fun ω ↦
      sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t) :=
    fun t ↦ (measurable_sgSavTrajX_and_surrogateRho η c x₀ fEval gEval hfEval hgEval hξ t).2
  refine ⟨hx, hr, hρ, fun t ↦ hgEval.comp ((hx t).prodMk (hξ t)), fun t ω ↦ ?_, fun t ω ↦ ?_⟩
  · exact ⟨sgSavTrajR_nonneg hη.le x₀ _ _ (fun _ x ↦ (ha.trans_le (hfa x _)).le) t,
      (sgSavTrajR_le_of_le hη.le x₀ _ _ (fun _ x ↦ (ha.trans_le (hfa x _)).le)
        (Nat.zero_le t)).trans (Real.sqrt_le_sqrt (hfB x₀ (ξ 0 ω)))⟩
  · exact ⟨sgSavSurrogateRho_nonneg hη.le x₀ _ _ (fun _ x ↦ (ha.trans_le (hfa x _)).le) t,
      sgSavSurrogateRho_le hη.le ha x₀ _ _ (fun _ x ↦ hfa x _) (fun _ x ↦ hfB x _) t⟩

omit [CompleteSpace E] in
private theorem integrable_r_succ_mul_G_sq {μ : Measure Ω} {η c a B : ℝ}
    (hη : 0 < η) (ha : 0 < a) (x₀ : E) (fEval : E → Ξ → ℝ) (gEval : E → Ξ → E)
    (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval))
    (hfa : ∀ x z, a ≤ fEval x z + c) (hfB : ∀ x z, fEval x z + c ≤ B)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t))
    (hG_sq_int : ∀ t, Integrable (fun ω ↦
      ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖ ^ 2) μ) (t : ℕ) :
    Integrable (fun ω ↦
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) (t + 1) *
        ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖ ^ 2) μ := by
  obtain ⟨_, hr_meas, _, hG_meas, hr_bound, _⟩ :=
    sgSav_stochTraj_meas_and_bounds hη ha x₀ fEval gEval hfEval hgEval hfa hfB hξ
  refine ((hG_sq_int t).const_mul (Real.sqrt B)).mono'
    ((hr_meas (t + 1)).mul ((hG_meas t).norm.pow_const 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hr_bound (t + 1) ω).1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hr_bound (t + 1) ω).2 (sq_nonneg _)

omit [CompleteSpace E] in
private theorem sgSav_stochTraj_error_integrables_and_tele {μ : Measure Ω} {η c a B γ σ₀ : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hγ : 0 ≤ γ) (x₀ : E) (f : E → ℝ) (gradF : E → E)
    (fEval : E → Ξ → ℝ) (gEval : E → Ξ → E)
    (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval)) (hgradMeas : Measurable gradF)
    (hfa : ∀ x z, a ≤ fEval x z + c) (hfB : ∀ x z, fEval x z + c ≤ B)
    (hgrad : ∀ x, ‖gradF x‖ ^ 2 ≤ γ ^ 2) {ξ : ℕ → Ω → Ξ} (hIndep : iIndepFun ξ μ)
    (hξ : ∀ t, Measurable (ξ t)) (hfUnbiased : ∀ t x, ∫ ω, fEval x (ξ t ω) ∂μ = f x)
    (hgVarInt : ∀ t x, Integrable (fun ω ↦ ‖gEval x (ξ t ω) - gradF x‖ ^ 2) μ)
    (hgVar : ∀ t x, ∫ ω, ‖gEval x (ξ t ω) - gradF x‖ ^ 2 ∂μ ≤ σ₀ ^ 2) (T : ℕ) :
    (∀ t, Integrable (fun ω ↦
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t -
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) (t + 1)) μ) ∧
    (∀ t, Integrable (fun ω ↦
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) (t + 1) *
        ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖ ^ 2) μ) ∧
    (∀ t, Integrable (fun ω ↦
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) (t + 1) *
        |⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) -
          gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω),
          gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)⟫|) μ) ∧
    (∀ t, Integrable (fun ω ↦
      η * (sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t -
          sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) (t + 1)) *
        ⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t),
          gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)⟫) μ) ∧
    (∫ ω, (∑ t ∈ Finset.range T,
      (sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t -
       sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) (t + 1))) ∂μ ≤
      Real.sqrt (f x₀ + c)) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  obtain ⟨_, hr0_exp⟩ :=
    expected_r_zero_sq_and_le (η := η) ha x₀ f fEval gEval hfEval hfa hfB hξ hfUnbiased
  obtain ⟨hx_meas, hr_meas, hρ_meas, hG_meas, hr_bound, hρ_bound⟩ :=
    sgSav_stochTraj_meas_and_bounds hη ha x₀ fEval gEval hfEval hgEval hfa hfB hξ
  have htb := fun t ↦ sgSav_traj_grad_bounds hη ha hγ x₀ fEval gEval gradF hfEval hgEval hgradMeas
    hfa hfB hgrad hIndep hξ hgVarInt hgVar t
  have hG_sq_int : ∀ t, Integrable (fun ω ↦
      ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖ ^ 2) μ := fun t ↦ (htb t).2.2.2.2.1
  have hGt_norm_int : ∀ t, Integrable (fun ω ↦
      ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖) μ := fun t ↦ (htb t).2.2.2.1
  have hgrad_norm : ∀ x, ‖gradF x‖ ≤ γ := fun x ↦ by
    have hsq := hgrad x; nlinarith [norm_nonneg (gradF x)]
  have hr_sub_int : ∀ t, Integrable (fun ω ↦
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t -
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) (t + 1)) μ :=
    fun t ↦ by
      refine Integrable.of_bound ((hr_meas t).sub (hr_meas (t + 1))).aestronglyMeasurable
        (Real.sqrt B) (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) t -
          sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) (t + 1) :=
        sub_nonneg.2 (sgSavTrajR_succ_le hη.le x₀ _ _
          (fun _ x ↦ (ha.trans_le (hfa x _)).le) t)
      rw [Real.norm_of_nonneg hnn]; linarith [(hr_bound t ω).2, (hr_bound (t + 1) ω).1]
  have hrG_int := integrable_r_succ_mul_G_sq hη ha x₀ fEval gEval hfEval hgEval hfa hfB hξ hG_sq_int
  have hD_int : ∀ t, Integrable (fun ω ↦
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) (t + 1) *
        |⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) -
          gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω),
          gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)⟫|) μ := fun t ↦ by
    have hm : Measurable (fun ω ↦
        sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) (t + 1) *
          |⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t) -
            gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω),
            gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)⟫|) :=
      (hr_meas (t + 1)).mul
        (continuous_abs.measurable.comp (continuous_inner.measurable.comp
          (((hgradMeas.comp (hx_meas t)).sub (hG_meas t)).prodMk (hG_meas t))))
    have hdiff_sq' : Integrable (fun ω ↦
        ‖gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) -
          gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖ ^ 2) μ := by
      have heq : (fun ω ↦
          ‖gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t) -
            gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖ ^ 2) =
          fun ω ↦ ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω) -
            gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t)‖ ^ 2 := by ext ω; rw [norm_sub_rev]
      rw [heq]; exact (htb t).1
    refine ((hdiff_sq'.add (hG_sq_int t)).const_mul (Real.sqrt B)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hr_bound (t + 1) ω).1 (abs_nonneg _))]
    dsimp only [Pi.add_apply]
    have hcs := abs_real_inner_le_norm
      (gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t) -
        gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω))
      (gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω))
    have ham : |⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) t) -
        gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω),
        gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)⟫| ≤
        ‖gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) -
          gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖ ^ 2 +
        ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) -
          gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖ -
        ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖)]
    exact mul_le_mul (hr_bound (t + 1) ω).2 ham (abs_nonneg _) (Real.sqrt_nonneg _)
  have hlhs_int : ∀ t, Integrable (fun ω ↦
      η * (sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t -
          sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) (t + 1)) *
        ⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t),
          gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)⟫) μ := fun t ↦ by
    have hm : Measurable (fun ω ↦
        sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) (t + 1) *
          ⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t),
            gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)⟫) :=
      (hρ_meas (t + 1)).mul
        (continuous_inner.measurable.comp ((hgradMeas.comp (hx_meas t)).prodMk (hG_meas t)))
    have hp1 : Integrable (fun ω ↦
        sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
          (fun s x ↦ gEval x (ξ s ω)) (t + 1) *
          ⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t),
            gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)⟫) μ := by
      refine ((hGt_norm_int t).const_mul ((Real.sqrt B / Real.sqrt a) * γ)).mono'
        hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_bound (t + 1) ω).1]
      have hcs := (abs_real_inner_le_norm
          (gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t))
          (gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t)
            (ξ t ω))).trans
        (mul_le_mul_of_nonneg_right (hgrad_norm _) (norm_nonneg _))
      calc sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) (t + 1) *
            |⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
                (fun s x ↦ gEval x (ξ s ω)) t),
              gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
                (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)⟫|
        _ ≤ (Real.sqrt B / Real.sqrt a) *
              (γ * ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
                (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖) :=
            mul_le_mul (hρ_bound (t + 1) ω).2 hcs (abs_nonneg _) (by positivity)
        _ = (Real.sqrt B / Real.sqrt a) * γ *
              ‖gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
                (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)‖ := by ring
    have heq : (fun ω ↦
        η * (sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t -
            sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) (t + 1)) *
          ⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t),
            gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)⟫) =
        fun ω ↦ η * (sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) t *
            ⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
                (fun s x ↦ gEval x (ξ s ω)) t),
              gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
                (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)⟫) -
          η * (sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω))
              (fun s x ↦ gEval x (ξ s ω)) (t + 1) *
            ⟪gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
                (fun s x ↦ gEval x (ξ s ω)) t),
              gEval (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
                (fun s x ↦ gEval x (ξ s ω)) t) (ξ t ω)⟫) := by ext ω; ring
    rw [heq]; exact ((htb t).2.2.2.2.2.const_mul η).sub (hp1.const_mul η)
  have htele_r : ∫ ω, (∑ t ∈ Finset.range T,
      (sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t -
       sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) (t + 1))) ∂μ ≤
      Real.sqrt (f x₀ + c) := by
    have hr0_int : Integrable (fun ω ↦
        sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) 0) μ := by
      refine Integrable.of_bound (hr_meas 0).aestronglyMeasurable (Real.sqrt B)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hr_bound 0 ω).1]; exact (hr_bound 0 ω).2
    have h1 := integral_mono (integrable_finset_sum_real _ _ fun t _ ↦ hr_sub_int t) hr0_int
      fun ω ↦ by
        have ht : ∀ n, (∑ t ∈ Finset.range n,
            (sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t -
             sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
               (fun s x ↦ gEval x (ξ s ω)) (t + 1))) =
            sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) 0 -
            sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) n :=
          fun n ↦ by
            induction n with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, ih]; ring
        linarith [ht T, (hr_bound T ω).1]
    exact h1.trans hr0_exp
  exact ⟨hr_sub_int, hrG_int, hD_int, hlhs_int, htele_r⟩

omit [CompleteSpace E] in
private theorem expected_C_E_D_cross {μ : Measure Ω} {η c a B γ σ₀ : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ₀) (x₀ : E) (f : E → ℝ)
    (gradF : E → E) (fEval : E → Ξ → ℝ) (gEval : E → Ξ → E)
    (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval)) (hgradMeas : Measurable gradF)
    (hfa : ∀ x z, a ≤ fEval x z + c) (hfB : ∀ x z, fEval x z + c ≤ B)
    (hgrad : ∀ x, ‖gradF x‖ ^ 2 ≤ γ ^ 2) {ξ : ℕ → Ω → Ξ} (hIndep : iIndepFun ξ μ)
    (hξ : ∀ t, Measurable (ξ t)) (hfUnbiased : ∀ t x, ∫ ω, fEval x (ξ t ω) ∂μ = f x)
    (hgVarInt : ∀ t x, Integrable (fun ω ↦ ‖gEval x (ξ t ω) - gradF x‖ ^ 2) μ)
    (hgVar : ∀ t x, ∫ ω, ‖gEval x (ξ t ω) - gradF x‖ ^ 2 ∂μ ≤ σ₀ ^ 2) (T : ℕ) :
    let xTraj : ℕ → Ω → E := fun t ω ↦
      sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
    let rTraj : ℕ → Ω → ℝ := fun t ω ↦
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
    let ρPrev : ℕ → Ω → ℝ := fun t ω ↦
      sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
    let G : ℕ → Ω → E := fun t ω ↦ gEval (xTraj t ω) (ξ t ω)
    (∫ ω, (∑ t ∈ Finset.range T, rTraj (t + 1) ω * ‖G t ω‖ ^ 2) ∂μ ≤
        (2 * B / η) * Real.sqrt (f x₀ + c)) ∧
    (∫ ω, (∑ t ∈ Finset.range T, ρPrev (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2) ∂μ ≤
        2 * (f x₀ + c) * B / (a * η)) ∧
    (∫ ω, (∑ t ∈ Finset.range T, rTraj (t + 1) ω * |⟪gradF (xTraj t ω) - G t ω, G t ω⟫|) ∂μ ≤
        Real.sqrt T * σ₀ * Real.sqrt (2 * (f x₀ + c) * B ^ 2 / (a * η))) ∧
    (∫ ω, (∑ t ∈ Finset.range T, (rTraj t ω - rTraj (t + 1) ω) * ‖G t ω - gradF (xTraj t ω)‖) ∂μ ≤
        Real.sqrt (B * T) * σ₀) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (μ := μ)
  have hBpos : 0 < B := ha.trans_le ((hfa x₀ (ξ 0 ω₀)).trans (hfB x₀ (ξ 0 ω₀)))
  intro xTraj rTraj ρPrev G
  obtain ⟨hr0_sq_exp, hr0_exp⟩ :=
    expected_r_zero_sq_and_le (η := η) ha x₀ f fEval gEval hfEval hfa hfB hξ hfUnbiased
  obtain ⟨hx_meas, hr_meas, hρ_meas, hG_meas, hr_bound, hρ_bound⟩ :=
    sgSav_stochTraj_meas_and_bounds hη ha x₀ fEval gEval hfEval hgEval hfa hfB hξ
  have htb := fun t ↦ sgSav_traj_grad_bounds hη ha hγ x₀ fEval gEval gradF hfEval hgEval hgradMeas
    hfa hfB hgrad hIndep hξ hgVarInt hgVar t
  have hG_sq_int : ∀ t, Integrable (fun ω ↦ ‖G t ω‖ ^ 2) μ := fun t ↦ (htb t).2.2.2.2.1
  have hdiff_sq_int : ∀ t, Integrable (fun ω ↦ ‖G t ω - gradF (xTraj t ω)‖ ^ 2) μ :=
    fun t ↦ (htb t).1
  have hdiff_sq_le : ∀ t, ∫ ω, ‖G t ω - gradF (xTraj t ω)‖ ^ 2 ∂μ ≤ σ₀ ^ 2 :=
    fun t ↦ (htb t).2.1
  have hdiff_int : ∀ t, Integrable (fun ω ↦ ‖G t ω - gradF (xTraj t ω)‖) μ :=
    fun t ↦ (htb t).2.2.1
  have hr0_sq_int : Integrable (fun ω ↦ rTraj 0 ω ^ 2) μ := by
    refine Integrable.of_bound ((hr_meas 0).pow_const 2).aestronglyMeasurable (Real.sqrt B ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hr_bound 0 ω).1 (hr_bound 0 ω).2 2
  have hr_mul_int : ∀ t, Integrable (fun ω ↦ rTraj (t + 1) ω * ‖G t ω‖ ^ 2) μ :=
    integrable_r_succ_mul_G_sq hη ha x₀ fEval gEval hfEval hgEval hfa hfB hξ hG_sq_int
  have hρ_mul_int : ∀ t, Integrable (fun ω ↦ ρPrev (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2) μ := fun t ↦ by
    refine ((hG_sq_int t).const_mul ((Real.sqrt B / Real.sqrt a) ^ 2)).mono'
      (((hρ_meas (t + 1)).pow_const 2).mul ((hG_meas t).norm.pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hρ_bound (t + 1) ω).1 (hρ_bound (t + 1) ω).2 2) (sq_nonneg _)
  have hr_sq_mul_int : ∀ t, Integrable (fun ω ↦ rTraj (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2) μ :=
    fun t ↦ by
      refine ((hG_sq_int t).const_mul (Real.sqrt B ^ 2)).mono'
        (((hr_meas (t + 1)).pow_const 2).mul ((hG_meas t).norm.pow_const 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hr_bound (t + 1) ω).1 (hr_bound (t + 1) ω).2 2) (sq_nonneg _)
  have hC_exp : ∫ ω, (∑ t ∈ Finset.range T, rTraj (t + 1) ω * ‖G t ω‖ ^ 2) ∂μ ≤
      (2 * B / η) * Real.sqrt (f x₀ + c) := by
    have hr0_int : Integrable (fun ω ↦ rTraj 0 ω) μ := by
      refine Integrable.of_bound (hr_meas 0).aestronglyMeasurable (Real.sqrt B)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hr_bound 0 ω).1]; exact (hr_bound 0 ω).2
    have hpt := integral_mono (integrable_finset_sum_real _ _ fun t _ ↦ hr_mul_int t)
      (hr0_int.const_mul (2 * B / η))
      (fun ω ↦ sgSav_sum_r_mul_grad_norm_sq_le hη x₀ _ _
        (fun _ x ↦ ha.trans_le (hfa x _)) (fun _ x ↦ hfB x _) T)
    rw [integral_const_mul] at hpt
    exact hpt.trans (mul_le_mul_of_nonneg_left hr0_exp (by positivity))
  have hE_exp : ∫ ω, (∑ t ∈ Finset.range T, ρPrev (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2) ∂μ ≤
      2 * (f x₀ + c) * B / (a * η) := by
    have hpt := integral_mono (integrable_finset_sum_real _ _ fun t _ ↦ hρ_mul_int t)
      (hr0_sq_int.const_mul (2 * B / (a * η)))
      (fun ω ↦ sgSav_sum_rho_sq_mul_grad_norm_sq_le hη ha x₀ _ _
        (fun _ x ↦ hfa x _) (fun _ x ↦ hfB x _) T)
    rw [integral_const_mul, hr0_sq_exp] at hpt
    exact hpt.trans_eq (by ring)
  have hEr_sq_exp : ∫ ω, (∑ t ∈ Finset.range T, rTraj (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2) ∂μ ≤
      2 * (f x₀ + c) * B ^ 2 / (a * η) := by
    have hpt := integral_mono (integrable_finset_sum_real _ _ fun t _ ↦ hr_sq_mul_int t)
      (hr0_sq_int.const_mul (2 * B ^ 2 / (a * η)))
      (fun ω ↦ sgSav_sum_r_sq_mul_grad_norm_sq_le hη ha x₀ _ _
        (fun _ x ↦ hfa x _) (fun _ x ↦ hfB x _) T)
    rw [integral_const_mul, hr0_sq_exp] at hpt
    exact hpt.trans_eq (by ring)
  have hD_exp : ∫ ω, (∑ t ∈ Finset.range T,
      rTraj (t + 1) ω * |⟪gradF (xTraj t ω) - G t ω, G t ω⟫|) ∂μ ≤
      Real.sqrt T * σ₀ * Real.sqrt (2 * (f x₀ + c) * B ^ 2 / (a * η)) := by
    have hpair_int : ∀ t, Integrable (fun ω ↦
        ‖G t ω - gradF (xTraj t ω)‖ * (rTraj (t + 1) ω * ‖G t ω‖)) μ := fun t ↦ by
      have hm : Measurable (fun ω ↦ ‖G t ω - gradF (xTraj t ω)‖ *
          (rTraj (t + 1) ω * ‖G t ω‖)) :=
        ((hG_meas t).sub (hgradMeas.comp (hx_meas t))).norm.mul
          ((hr_meas (t + 1)).mul (hG_meas t).norm)
      refine ((hdiff_sq_int t).add (hr_sq_mul_int t)).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
        (mul_nonneg (hr_bound (t + 1) ω).1 (norm_nonneg _)))]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖G t ω - gradF (xTraj t ω)‖ - rTraj (t + 1) ω * ‖G t ω‖)]
    have hD_int : ∀ t, Integrable (fun ω ↦
        rTraj (t + 1) ω * |⟪gradF (xTraj t ω) - G t ω, G t ω⟫|) μ := fun t ↦ by
      have hm : Measurable (fun ω ↦ rTraj (t + 1) ω * |⟪gradF (xTraj t ω) - G t ω, G t ω⟫|) :=
        (hr_meas (t + 1)).mul
          (continuous_abs.measurable.comp (continuous_inner.measurable.comp
            (((hgradMeas.comp (hx_meas t)).sub (hG_meas t)).prodMk (hG_meas t))))
      refine (hpair_int t).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hr_bound (t + 1) ω).1 (abs_nonneg _))]
      have hcs := abs_real_inner_le_norm (gradF (xTraj t ω) - G t ω) (G t ω)
      rw [norm_sub_rev] at hcs
      calc rTraj (t + 1) ω * |⟪gradF (xTraj t ω) - G t ω, G t ω⟫|
        _ ≤ rTraj (t + 1) ω * (‖G t ω - gradF (xTraj t ω)‖ * ‖G t ω‖) :=
            mul_le_mul_of_nonneg_left hcs (hr_bound (t + 1) ω).1
        _ = ‖G t ω - gradF (xTraj t ω)‖ * (rTraj (t + 1) ω * ‖G t ω‖) := by ring
    have hle1 : ∫ ω, (∑ t ∈ Finset.range T,
          rTraj (t + 1) ω * |⟪gradF (xTraj t ω) - G t ω, G t ω⟫|) ∂μ ≤
        ∫ ω, (∑ t ∈ Finset.range T,
          ‖G t ω - gradF (xTraj t ω)‖ * (rTraj (t + 1) ω * ‖G t ω‖)) ∂μ := by
      refine integral_mono (integrable_finset_sum_real _ _ fun t _ ↦ hD_int t)
        (integrable_finset_sum_real _ _ fun t _ ↦ hpair_int t)
        (fun ω ↦ Finset.sum_le_sum fun t _ ↦ ?_)
      have hcs := abs_real_inner_le_norm (gradF (xTraj t ω) - G t ω) (G t ω)
      rw [norm_sub_rev] at hcs
      calc rTraj (t + 1) ω * |⟪gradF (xTraj t ω) - G t ω, G t ω⟫|
        _ ≤ rTraj (t + 1) ω * (‖G t ω - gradF (xTraj t ω)‖ * ‖G t ω‖) :=
            mul_le_mul_of_nonneg_left hcs (hr_bound (t + 1) ω).1
        _ = ‖G t ω - gradF (xTraj t ω)‖ * (rTraj (t + 1) ω * ‖G t ω‖) := by ring
    have hcs := integral_sum_mul_le_sqrt_mul_sqrt (Finset.range T)
      (fun t ω ↦ ‖G t ω - gradF (xTraj t ω)‖)
      (fun t ω ↦ rTraj (t + 1) ω * ‖G t ω‖)
      (fun t _ ↦ hdiff_sq_int t)
      (fun t _ ↦ by
        have h2 : (fun ω ↦ (rTraj (t + 1) ω * ‖G t ω‖) ^ 2) =
            fun ω ↦ rTraj (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2 := by ext ω; ring
        rw [h2]; exact hr_sq_mul_int t)
      (fun t _ ↦ hpair_int t)
    have hU : ∫ ω, (∑ t ∈ Finset.range T, ‖G t ω - gradF (xTraj t ω)‖ ^ 2) ∂μ ≤ T * σ₀ ^ 2 := by
      rw [integral_finset_sum_real _ _ fun t _ ↦ hdiff_sq_int t]
      calc ∑ t ∈ Finset.range T, ∫ ω, ‖G t ω - gradF (xTraj t ω)‖ ^ 2 ∂μ
        _ ≤ ∑ _ ∈ Finset.range T, σ₀ ^ 2 := Finset.sum_le_sum fun t _ ↦ hdiff_sq_le t
        _ = T * σ₀ ^ 2 := by simp
    have hV : ∫ ω, (∑ t ∈ Finset.range T, (rTraj (t + 1) ω * ‖G t ω‖) ^ 2) ∂μ ≤
        2 * (f x₀ + c) * B ^ 2 / (a * η) := by
      have h2 : (fun ω ↦ ∑ t ∈ Finset.range T, (rTraj (t + 1) ω * ‖G t ω‖) ^ 2) =
          fun ω ↦ ∑ t ∈ Finset.range T, rTraj (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2 := by
        ext ω; refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [h2]; exact hEr_sq_exp
    have hU_sqrt : Real.sqrt (∫ ω, (∑ t ∈ Finset.range T, ‖G t ω - gradF (xTraj t ω)‖ ^ 2) ∂μ) ≤
        Real.sqrt T * σ₀ := by
      calc Real.sqrt (∫ ω, (∑ t ∈ Finset.range T, ‖G t ω - gradF (xTraj t ω)‖ ^ 2) ∂μ)
        _ ≤ Real.sqrt (T * σ₀ ^ 2) := Real.sqrt_le_sqrt hU
        _ = Real.sqrt T * σ₀ := by rw [Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq hσ]
    exact hle1.trans (hcs.trans
      (mul_le_mul hU_sqrt (Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _) (by positivity)))
  have hcross_exp : ∫ ω, (∑ t ∈ Finset.range T,
      (rTraj t ω - rTraj (t + 1) ω) * ‖G t ω - gradF (xTraj t ω)‖) ∂μ ≤
      Real.sqrt (B * T) * σ₀ := by
    have hU_int : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ (rTraj t ω - rTraj (t + 1) ω) ^ 2) μ :=
      fun t _ ↦ by
        refine Integrable.of_bound
          (((hr_meas t).sub (hr_meas (t + 1))).pow_const 2).aestronglyMeasurable
          (Real.sqrt B ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
        have hsub_nn : 0 ≤ rTraj t ω - rTraj (t + 1) ω :=
          sub_nonneg.2 (sgSavTrajR_succ_le hη.le x₀ _ _ (fun _ x ↦ (ha.trans_le (hfa x _)).le) t)
        have hsub_le : rTraj t ω - rTraj (t + 1) ω ≤ Real.sqrt B := by
          linarith [(hr_bound t ω).2, (hr_bound (t + 1) ω).1]
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ hsub_nn hsub_le 2
    have hcross_int : ∀ t ∈ Finset.range T, Integrable (fun ω ↦
        (rTraj t ω - rTraj (t + 1) ω) * ‖G t ω - gradF (xTraj t ω)‖) μ := fun t _ ↦ by
      have hm : Measurable (fun ω ↦
          (rTraj t ω - rTraj (t + 1) ω) * ‖G t ω - gradF (xTraj t ω)‖) :=
        ((hr_meas t).sub (hr_meas (t + 1))).mul
          ((hG_meas t).sub (hgradMeas.comp (hx_meas t))).norm
      refine ((hdiff_int t).const_mul (Real.sqrt B)).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hsub_nn : 0 ≤ rTraj t ω - rTraj (t + 1) ω :=
        sub_nonneg.2 (sgSavTrajR_succ_le hη.le x₀ _ _ (fun _ x ↦ (ha.trans_le (hfa x _)).le) t)
      have hsub_le : rTraj t ω - rTraj (t + 1) ω ≤ Real.sqrt B := by
        linarith [(hr_bound t ω).2, (hr_bound (t + 1) ω).1]
      rw [Real.norm_of_nonneg (mul_nonneg hsub_nn (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right hsub_le (norm_nonneg _)
    have hcs := integral_sum_mul_le_sqrt_mul_sqrt (Finset.range T)
      (fun t ω ↦ rTraj t ω - rTraj (t + 1) ω)
      (fun t ω ↦ ‖G t ω - gradF (xTraj t ω)‖)
      hU_int (fun t _ ↦ hdiff_sq_int t) hcross_int
    have hU_le : ∫ ω, (∑ t ∈ Finset.range T, (rTraj t ω - rTraj (t + 1) ω) ^ 2) ∂μ ≤ B := by
      refine (integral_mono (integrable_finset_sum_real _ _ hU_int) (integrable_const B)
        fun ω ↦ ?_).trans (by simp)
      have hdrop := sum_sgSav_energy_drop hη x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) (fun _ x ↦ ha.trans_le (hfa x _)) T
      have h1 : (∑ t ∈ Finset.range T, (rTraj t ω - rTraj (t + 1) ω) ^ 2) ≤
          rTraj 0 ω ^ 2 - rTraj T ω ^ 2 := by
        calc ∑ t ∈ Finset.range T, (rTraj t ω - rTraj (t + 1) ω) ^ 2
          _ ≤ ∑ t ∈ Finset.range T, ((rTraj (t + 1) ω - rTraj t ω) ^ 2 +
                (1 / η) * ‖xTraj (t + 1) ω - xTraj t ω‖ ^ 2) := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              have hsq : (rTraj t ω - rTraj (t + 1) ω) ^ 2 =
                  (rTraj (t + 1) ω - rTraj t ω) ^ 2 := by ring
              have hnn : 0 ≤ (1 / η) * ‖xTraj (t + 1) ω - xTraj t ω‖ ^ 2 := by positivity
              linarith
          _ = rTraj 0 ω ^ 2 - rTraj T ω ^ 2 := hdrop
      have hr0_sq : rTraj 0 ω ^ 2 ≤ B := by
        rw [show rTraj 0 ω = Real.sqrt (fEval x₀ (ξ 0 ω) + c) from rfl,
          Real.sq_sqrt (ha.trans_le (hfa x₀ (ξ 0 ω))).le]
        exact hfB x₀ (ξ 0 ω)
      nlinarith [sq_nonneg (rTraj T ω)]
    have hV_le : ∫ ω, (∑ t ∈ Finset.range T, ‖G t ω - gradF (xTraj t ω)‖ ^ 2) ∂μ ≤ T * σ₀ ^ 2 := by
      rw [integral_finset_sum_real _ _ fun t _ ↦ hdiff_sq_int t]
      calc ∑ t ∈ Finset.range T, ∫ ω, ‖G t ω - gradF (xTraj t ω)‖ ^ 2 ∂μ
        _ ≤ ∑ _ ∈ Finset.range T, σ₀ ^ 2 := Finset.sum_le_sum fun t _ ↦ hdiff_sq_le t
        _ = T * σ₀ ^ 2 := by simp
    have hV_sqrt : Real.sqrt (∫ ω, (∑ t ∈ Finset.range T, ‖G t ω - gradF (xTraj t ω)‖ ^ 2) ∂μ) ≤
        Real.sqrt T * σ₀ := by
      calc Real.sqrt (∫ ω, (∑ t ∈ Finset.range T, ‖G t ω - gradF (xTraj t ω)‖ ^ 2) ∂μ)
        _ ≤ Real.sqrt (T * σ₀ ^ 2) := Real.sqrt_le_sqrt hV_le
        _ = Real.sqrt T * σ₀ := by rw [Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq hσ]
    calc ∫ ω, (∑ t ∈ Finset.range T,
          (rTraj t ω - rTraj (t + 1) ω) * ‖G t ω - gradF (xTraj t ω)‖) ∂μ
      _ ≤ Real.sqrt (∫ ω, (∑ t ∈ Finset.range T, (rTraj t ω - rTraj (t + 1) ω) ^ 2) ∂μ) *
            Real.sqrt (∫ ω, (∑ t ∈ Finset.range T, ‖G t ω - gradF (xTraj t ω)‖ ^ 2) ∂μ) := hcs
      _ ≤ Real.sqrt B * (Real.sqrt T * σ₀) :=
          mul_le_mul (Real.sqrt_le_sqrt hU_le) hV_sqrt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (B * T) * σ₀ := by rw [← mul_assoc, ← Real.sqrt_mul hBpos.le]
  exact ⟨hC_exp, hE_exp, hD_exp, hcross_exp⟩

private theorem expected_surrogate_weighted_sum_le {μ : Measure Ω} {η c a B γ σ₀ L fStar : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hγ : 0 ≤ γ) (x₀ : E) (f : E → ℝ) (gradF : E → E)
    (fEval : E → Ξ → ℝ) (gEval : E → Ξ → E)
    (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval))
    (hfa : ∀ x z, a ≤ fEval x z + c) (hfB : ∀ x z, fEval x z + c ≤ B)
    (hfStar : ∀ x, fStar ≤ f x) (hgrad : ∀ x, ‖gradF x‖ ^ 2 ≤ γ ^ 2)
    (hfSmooth : TauCeti.HasLipschitzGrad L f gradF)
    {ξ : ℕ → Ω → Ξ} (hIndep : iIndepFun ξ μ) (hξ : ∀ t, Measurable (ξ t))
    (hgUnbiased : ∀ t x, ∫ ω, gEval x (ξ t ω) ∂μ = gradF x)
    (hgInt : ∀ t x, Integrable (fun ω ↦ gEval x (ξ t ω)) μ)
    (hgVarInt : ∀ t x, Integrable (fun ω ↦ ‖gEval x (ξ t ω) - gradF x‖ ^ 2) μ)
    (hgVar : ∀ t x, ∫ ω, ‖gEval x (ξ t ω) - gradF x‖ ^ 2 ∂μ ≤ σ₀ ^ 2) (T : ℕ) :
    let xTraj : ℕ → Ω → E := fun t ω ↦
      sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
    let rTraj : ℕ → Ω → ℝ := fun t ω ↦
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
    let ρPrev : ℕ → Ω → ℝ := fun t ω ↦
      sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
    let G : ℕ → Ω → E := fun t ω ↦ gEval (xTraj t ω) (ξ t ω)
    (η / Real.sqrt B) * (∑ t ∈ Finset.range T, ∫ ω, rTraj t ω * ‖gradF (xTraj t ω)‖ ^ 2 ∂μ) ≤
      (f x₀ - fStar) +
        (∑ t ∈ Finset.range T,
          ∫ ω, η * (ρPrev t ω - ρPrev (t + 1) ω) * ⟪gradF (xTraj t ω), G t ω⟫ ∂μ) +
        (L / 2) * η ^ 2 * ∫ ω, (∑ t ∈ Finset.range T, ρPrev (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2) ∂μ := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (μ := μ)
  have hBpos : 0 < B := ha.trans_le ((hfa x₀ (ξ 0 ω₀)).trans (hfB x₀ (ξ 0 ω₀)))
  have hgradMeas : Measurable gradF := hfSmooth.continuous_grad.measurable
  intro xTraj rTraj ρPrev G
  obtain ⟨hx_meas, hr_meas, hρ_meas, hG_meas, _, hρ_bound⟩ :=
    sgSav_stochTraj_meas_and_bounds hη ha x₀ fEval gEval hfEval hgEval hfa hfB hξ
  have hf_int : ∀ t, Integrable (fun ω ↦ f (xTraj t ω)) μ := fun t ↦
    integrable_f_traj' hη ha hγ x₀ f gradF fEval gEval hfEval hgEval hfa hfB hfStar hgrad
      hfSmooth hξ t
  have htb := fun t ↦ sgSav_traj_grad_bounds hη ha hγ x₀ fEval gEval gradF hfEval hgEval hgradMeas
    hfa hfB hgrad hIndep hξ hgVarInt hgVar t
  have hG_sq_int : ∀ t, Integrable (fun ω ↦ ‖G t ω‖ ^ 2) μ := fun t ↦ (htb t).2.2.2.2.1
  have hρ_bound : ∀ t ω, 0 ≤ ρPrev t ω ∧ ρPrev t ω ≤ Real.sqrt B / Real.sqrt a := fun t ω ↦
    ⟨sgSavSurrogateRho_nonneg hη.le x₀ _ _ (fun _ x ↦ (ha.trans_le (hfa x _)).le) t,
      sgSavSurrogateRho_le hη.le ha x₀ _ _ (fun _ x ↦ hfa x _) (fun _ x ↦ hfB x _) t⟩
  have hρ_mul_G_sq_int : ∀ t, Integrable (fun ω ↦ ρPrev (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2) μ :=
    fun t ↦ by
      refine ((hG_sq_int t).const_mul ((Real.sqrt B / Real.sqrt a) ^ 2)).mono'
        (((hρ_meas (t + 1)).pow_const 2).mul ((hG_meas t).norm.pow_const 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hρ_bound (t + 1) ω).1 (hρ_bound (t + 1) ω).2 2) (sq_nonneg _)
  have hρ_grad_sq_int : ∀ t, Integrable (fun ω ↦ ρPrev t ω * ‖gradF (xTraj t ω)‖ ^ 2) μ :=
    fun t ↦ by
      refine Integrable.of_bound
        ((hρ_meas t).mul ((hgradMeas.comp (hx_meas t)).norm.pow_const 2)).aestronglyMeasurable
        ((Real.sqrt B / Real.sqrt a) * γ ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hρ_bound t ω).1 (sq_nonneg _))]
      exact mul_le_mul (hρ_bound t ω).2 (hgrad _) (sq_nonneg _) (by positivity)
  have hstep_exp : ∀ t : ℕ,
      η * ∫ ω, ρPrev t ω * ‖gradF (xTraj t ω)‖ ^ 2 ∂μ ≤
        (∫ ω, f (xTraj t ω) ∂μ - ∫ ω, f (xTraj (t + 1) ω) ∂μ) +
          ∫ ω, η * (ρPrev t ω - ρPrev (t + 1) ω) * ⟪gradF (xTraj t ω), G t ω⟫ ∂μ +
          (L / 2) * η ^ 2 * ∫ ω, ρPrev (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2 ∂μ := by
    intro t
    have hprod_t := (htb t).2.2.2.2.2
    have hGt_norm_int := (htb t).2.2.2.1
    have hgrad_norm : ∀ x, ‖gradF x‖ ≤ γ := fun x ↦ by
      have hsq := hgrad x; nlinarith [norm_nonneg (gradF x)]
    have hprod_t1 : Integrable (fun ω ↦ ρPrev (t + 1) ω * ⟪gradF (xTraj t ω), G t ω⟫) μ := by
      have hm : Measurable (fun ω ↦ ρPrev (t + 1) ω * ⟪gradF (xTraj t ω), G t ω⟫) :=
        (hρ_meas (t + 1)).mul
          (continuous_inner.measurable.comp ((hgradMeas.comp (hx_meas t)).prodMk (hG_meas t)))
      refine (hGt_norm_int.const_mul ((Real.sqrt B / Real.sqrt a) * γ)).mono'
        hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_bound (t + 1) ω).1]
      have hcs := (abs_real_inner_le_norm (gradF (xTraj t ω)) (G t ω)).trans
        (mul_le_mul_of_nonneg_right (hgrad_norm _) (norm_nonneg _))
      calc ρPrev (t + 1) ω * |⟪gradF (xTraj t ω), G t ω⟫|
        _ ≤ (Real.sqrt B / Real.sqrt a) * (γ * ‖G t ω‖) :=
            mul_le_mul (hρ_bound (t + 1) ω).2 hcs (abs_nonneg _) (by positivity)
        _ = (Real.sqrt B / Real.sqrt a) * γ * ‖G t ω‖ := by ring
    have herr_int : Integrable (fun ω ↦
        η * (ρPrev t ω - ρPrev (t + 1) ω) * ⟪gradF (xTraj t ω), G t ω⟫) μ := by
      have heq : (fun ω ↦ η * (ρPrev t ω - ρPrev (t + 1) ω) * ⟪gradF (xTraj t ω), G t ω⟫) =
          fun ω ↦ η * (ρPrev t ω * ⟪gradF (xTraj t ω), G t ω⟫) -
            η * (ρPrev (t + 1) ω * ⟪gradF (xTraj t ω), G t ω⟫) := by ext ω; ring
      rw [heq]; exact (hprod_t.const_mul η).sub (hprod_t1.const_mul η)
    have hpt : ∀ ω, f (xTraj (t + 1) ω) ≤
        f (xTraj t ω) + (-η) * (ρPrev t ω * ⟪gradF (xTraj t ω), G t ω⟫) +
          η * (ρPrev t ω - ρPrev (t + 1) ω) * ⟪gradF (xTraj t ω), G t ω⟫ +
          (L / 2) * η ^ 2 * (ρPrev (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2) := by
      intro ω
      have hdesc := hfSmooth.apply_le_add_inner_add_div_norm_sq (xTraj t ω) (xTraj (t + 1) ω)
      have hx_upd := sgSavTrajX_succ_eq_sub_surrogateRho η c x₀
        (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
      have hdx : xTraj (t + 1) ω - xTraj t ω = -((η * ρPrev (t + 1) ω) • G t ω) := by
        change sgSavTrajX η c x₀ _ _ (t + 1) - sgSavTrajX η c x₀ _ _ t = _
        rw [hx_upd]; abel
      have h1 : ⟪gradF (xTraj t ω), xTraj (t + 1) ω - xTraj t ω⟫ =
          -(η * ρPrev (t + 1) ω) * ⟪gradF (xTraj t ω), G t ω⟫ := by
        rw [hdx, inner_neg_right, inner_smul_right]; ring
      have h2 : ‖xTraj (t + 1) ω - xTraj t ω‖ ^ 2 =
          η ^ 2 * (ρPrev (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2) := by
        rw [hdx, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      rw [h1, h2] at hdesc
      linarith [show -(η * ρPrev (t + 1) ω) * ⟪gradF (xTraj t ω), G t ω⟫ =
        (-η) * (ρPrev t ω * ⟪gradF (xTraj t ω), G t ω⟫) +
          η * (ρPrev t ω - ρPrev (t + 1) ω) * ⟪gradF (xTraj t ω), G t ω⟫ by ring]
    have hint := integral_mono (hf_int (t + 1))
      ((((hf_int t).add (hprod_t.const_mul (-η))).add herr_int).add
        ((hρ_mul_G_sq_int t).const_mul ((L / 2) * η ^ 2))) hpt
    have hint1 := integral_add (((hf_int t).add (hprod_t.const_mul (-η))).add herr_int)
      ((hρ_mul_G_sq_int t).const_mul ((L / 2) * η ^ 2))
    have hint2 := integral_add ((hf_int t).add (hprod_t.const_mul (-η))) herr_int
    have hint3 := integral_add (hf_int t) (hprod_t.const_mul (-η))
    dsimp only [Pi.add_apply] at hint1 hint2 hint3
    rw [hint2, hint3, integral_const_mul, integral_const_mul] at hint1
    have hint' := hint.trans_eq hint1
    have hunb := sgSav_expected_surrogate_inner_eq hη ha hγ x₀ fEval gEval gradF hfEval hgEval
      hgradMeas hfa hfB hgrad hIndep hξ hgUnbiased hgInt hgVarInt hgVar t
    change ∫ ω, ρPrev t ω * ⟪gradF (xTraj t ω), G t ω⟫ ∂μ =
      ∫ ω, ρPrev t ω * ‖gradF (xTraj t ω)‖ ^ 2 ∂μ at hunb
    rw [hunb] at hint'
    linarith
  have hsum_ρ : η * (∑ t ∈ Finset.range T, ∫ ω, ρPrev t ω * ‖gradF (xTraj t ω)‖ ^ 2 ∂μ) ≤
      (f x₀ - fStar) +
        (∑ t ∈ Finset.range T,
          ∫ ω, η * (ρPrev t ω - ρPrev (t + 1) ω) * ⟪gradF (xTraj t ω), G t ω⟫ ∂μ) +
        (L / 2) * η ^ 2 * ∫ ω, (∑ t ∈ Finset.range T, ρPrev (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2) ∂μ := by
    have htele_f : (∑ t ∈ Finset.range T, (∫ ω, f (xTraj t ω) ∂μ - ∫ ω, f (xTraj (t + 1) ω) ∂μ)) ≤
        f x₀ - fStar := by
      have ht : ∀ n, (∑ t ∈ Finset.range n, (∫ ω, f (xTraj t ω) ∂μ - ∫ ω, f (xTraj (t + 1) ω) ∂μ)) =
          ∫ ω, f (xTraj 0 ω) ∂μ - ∫ ω, f (xTraj n ω) ∂μ := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      rw [ht T]
      have hf0 : ∫ ω, f (xTraj 0 ω) ∂μ = f x₀ := by
        have h0 : (fun ω ↦ f (xTraj 0 ω)) = fun _ ↦ f x₀ := rfl
        rw [h0, integral_const]; simp
      have hfT : fStar ≤ ∫ ω, f (xTraj T ω) ∂μ := by
        simpa using integral_mono (integrable_const fStar) (hf_int T) (fun ω ↦ hfStar _)
      linarith
    have hsum1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep_exp t
    have hsum_int := integral_finset_sum_real (Finset.range T)
      (fun t ω ↦ ρPrev (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2) fun t _ ↦ hρ_mul_G_sq_int t
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← hsum_int] at hsum1
    linarith
  have hlow_r : (η / Real.sqrt B) *
      (∑ t ∈ Finset.range T, ∫ ω, rTraj t ω * ‖gradF (xTraj t ω)‖ ^ 2 ∂μ) ≤
      η * (∑ t ∈ Finset.range T, ∫ ω, ρPrev t ω * ‖gradF (xTraj t ω)‖ ^ 2 ∂μ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hr_int : Integrable (fun ω ↦ rTraj t ω * ‖gradF (xTraj t ω)‖ ^ 2) μ := by
      refine Integrable.of_bound
        ((hr_meas t).mul ((hgradMeas.comp (hx_meas t)).norm.pow_const 2)).aestronglyMeasurable
        (Real.sqrt B * γ ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hr_nn := sgSavTrajR_nonneg hη.le x₀ (fun s x ↦ fEval x (ξ s ω))
        (fun s x ↦ gEval x (ξ s ω)) (fun _ x ↦ (ha.trans_le (hfa x _)).le) t
      have hr_le : rTraj t ω ≤ Real.sqrt B :=
        (sgSavTrajR_le_of_le hη.le x₀ _ _ (fun _ x ↦ (ha.trans_le (hfa x _)).le)
          (Nat.zero_le t)).trans (Real.sqrt_le_sqrt (hfB x₀ (ξ 0 ω)))
      rw [Real.norm_of_nonneg (mul_nonneg hr_nn (sq_nonneg _))]
      exact mul_le_mul hr_le (hgrad _) (sq_nonneg _) (Real.sqrt_nonneg _)
    have hpt : ∀ ω, (η / Real.sqrt B) * (rTraj t ω * ‖gradF (xTraj t ω)‖ ^ 2) ≤
        η * (ρPrev t ω * ‖gradF (xTraj t ω)‖ ^ 2) := fun ω ↦ by
      have hdiv := sgSavTrajR_div_sqrt_le_surrogateRho hη.le ha x₀
        (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω))
        (fun _ x ↦ hfa x _) (fun _ x ↦ hfB x _) t
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv hη.le) (sq_nonneg ‖gradF (xTraj t ω)‖)
      calc (η / Real.sqrt B) * (rTraj t ω * ‖gradF (xTraj t ω)‖ ^ 2)
        _ = η * (rTraj t ω / Real.sqrt B) * ‖gradF (xTraj t ω)‖ ^ 2 := by ring
        _ ≤ η * ρPrev t ω * ‖gradF (xTraj t ω)‖ ^ 2 := hmul
        _ = η * (ρPrev t ω * ‖gradF (xTraj t ω)‖ ^ 2) := by ring
    have h1 := integral_mono (hr_int.const_mul (η / Real.sqrt B))
      ((hρ_grad_sq_int t).const_mul η) hpt
    rwa [integral_const_mul, integral_const_mul] at h1
  exact hlow_r.trans hsum_ρ

/-- **Stage I weighted gradient norm sum bound (`\eqref{eq:SG-SAV-recursive-bound-2}`, line 541)**:
`(η / √B) * ∑ t ∈ Finset.range T, 𝔼[r_t ‖∇f(x_t)‖^2] ≤ η * sgSavConvCF ...`. -/
theorem sgSav_sum_weighted_grad_norm_sq_le {μ : Measure Ω} {η c a B γ σ₀ L fStar : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ₀) (x₀ : E) (f : E → ℝ) (gradF : E → E)
    (fEval : E → Ξ → ℝ) (gEval : E → Ξ → E)
    (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval))
    (hfa : ∀ x z, a ≤ fEval x z + c) (hfB : ∀ x z, fEval x z + c ≤ B)
    (hfStar : ∀ x, fStar ≤ f x) (hgrad : ∀ x, ‖gradF x‖ ^ 2 ≤ γ ^ 2)
    (hfSmooth : TauCeti.HasLipschitzGrad L f gradF)
    {ξ : ℕ → Ω → Ξ} (hIndep : iIndepFun ξ μ) (hξ : ∀ t, Measurable (ξ t))
    (hfUnbiased : ∀ t x, ∫ ω, fEval x (ξ t ω) ∂μ = f x)
    (hgUnbiased : ∀ t x, ∫ ω, gEval x (ξ t ω) ∂μ = gradF x)
    (hgInt : ∀ t x, Integrable (fun ω ↦ gEval x (ξ t ω)) μ)
    (hgVarInt : ∀ t x, Integrable (fun ω ↦ ‖gEval x (ξ t ω) - gradF x‖ ^ 2) μ)
    (hgVar : ∀ t x, ∫ ω, ‖gEval x (ξ t ω) - gradF x‖ ^ 2 ∂μ ≤ σ₀ ^ 2) (T : ℕ) :
    (η / Real.sqrt B) * (∑ t ∈ Finset.range T,
        ∫ ω, sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t *
          ‖gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t)‖ ^ 2 ∂μ) ≤
      η * sgSavConvCF η c a B γ σ₀ L (f x₀) fStar T := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hgradMeas : Measurable gradF := hfSmooth.continuous_grad.measurable
  set xTraj : ℕ → Ω → E := fun t ω ↦
    sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
  set rTraj : ℕ → Ω → ℝ := fun t ω ↦
    sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
  set ρPrev : ℕ → Ω → ℝ := fun t ω ↦
    sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
  set G : ℕ → Ω → E := fun t ω ↦ gEval (xTraj t ω) (ξ t ω)
  have hdesc := expected_surrogate_weighted_sum_le hη ha hγ x₀ f gradF fEval gEval hfEval hgEval
    hfa hfB hfStar hgrad hfSmooth hIndep hξ hgUnbiased hgInt hgVarInt hgVar T
  obtain ⟨hC_exp, hE_exp, hD_exp, hcross_exp⟩ := expected_C_E_D_cross hη ha hγ hσ x₀ f gradF
    fEval gEval hfEval hgEval hgradMeas hfa hfB hgrad hIndep hξ hfUnbiased hgVarInt hgVar T
  obtain ⟨hx_meas, hr_meas, _, hG_meas, hr_bound, _⟩ :=
    sgSav_stochTraj_meas_and_bounds hη ha x₀ fEval gEval hfEval hgEval hfa hfB hξ
  have htb := fun t ↦ sgSav_traj_grad_bounds hη ha hγ x₀ fEval gEval gradF hfEval hgEval hgradMeas
    hfa hfB hgrad hIndep hξ hgVarInt hgVar t
  have hdiff_int : ∀ t, Integrable (fun ω ↦ ‖G t ω - gradF (xTraj t ω)‖) μ :=
    fun t ↦ (htb t).2.2.1
  obtain ⟨hr_sub_int, hrG_int, hD_int, hlhs_int, htele_r⟩ :=
    sgSav_stochTraj_error_integrables_and_tele hη ha hγ x₀ f gradF fEval gEval hfEval hgEval
      hgradMeas hfa hfB hgrad hIndep hξ hfUnbiased hgVarInt hgVar T
  have herr_sum : (∑ t ∈ Finset.range T,
      ∫ ω, η * (ρPrev t ω - ρPrev (t + 1) ω) * ⟪gradF (xTraj t ω), G t ω⟫ ∂μ) ≤
      (η * γ ^ 2 / Real.sqrt a) * Real.sqrt (f x₀ + c) +
        (η * γ / Real.sqrt a) * (Real.sqrt (B * T) * σ₀) +
        (2 * η / Real.sqrt a) * ((2 * B / η) * Real.sqrt (f x₀ + c)) +
        (2 * η / Real.sqrt a) * (Real.sqrt T * σ₀ *
          Real.sqrt (2 * (f x₀ + c) * B ^ 2 / (a * η))) := by
    have hcross_int : ∀ t, Integrable (fun ω ↦
        (rTraj t ω - rTraj (t + 1) ω) * ‖G t ω - gradF (xTraj t ω)‖) μ := fun t ↦ by
      refine ((hdiff_int t).const_mul (Real.sqrt B)).mono'
        (((hr_meas t).sub (hr_meas (t + 1))).mul
          ((hG_meas t).sub (hgradMeas.comp (hx_meas t))).norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ rTraj t ω - rTraj (t + 1) ω :=
        sub_nonneg.2 (sgSavTrajR_succ_le hη.le x₀ _ _
          (fun _ x ↦ (ha.trans_le (hfa x _)).le) t)
      rw [Real.norm_of_nonneg (mul_nonneg hnn (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (by linarith [(hr_bound t ω).2, (hr_bound (t + 1) ω).1])
        (norm_nonneg _)
    have hstep_le : ∀ t,
        ∫ ω, η * (ρPrev t ω - ρPrev (t + 1) ω) * ⟪gradF (xTraj t ω), G t ω⟫ ∂μ ≤
        (η * γ ^ 2 / Real.sqrt a) * ∫ ω, (rTraj t ω - rTraj (t + 1) ω) ∂μ +
          (η * γ / Real.sqrt a) *
            ∫ ω, (rTraj t ω - rTraj (t + 1) ω) * ‖G t ω - gradF (xTraj t ω)‖ ∂μ +
          (2 * η / Real.sqrt a) * ∫ ω, rTraj (t + 1) ω * ‖G t ω‖ ^ 2 ∂μ +
          (2 * η / Real.sqrt a) *
            ∫ ω, rTraj (t + 1) ω * |⟪gradF (xTraj t ω) - G t ω, G t ω⟫| ∂μ := by
      intro t
      have h1_int : Integrable (fun ω ↦
          (η * γ ^ 2 / Real.sqrt a) * (rTraj t ω - rTraj (t + 1) ω)) μ :=
        (hr_sub_int t).const_mul _
      have h2_int : Integrable (fun ω ↦
          (η * γ / Real.sqrt a) *
            ((rTraj t ω - rTraj (t + 1) ω) * ‖G t ω - gradF (xTraj t ω)‖)) μ :=
        (hcross_int t).const_mul _
      have h3_int : Integrable (fun ω ↦
          (2 * η / Real.sqrt a) * (rTraj (t + 1) ω * ‖G t ω‖ ^ 2)) μ :=
        (hrG_int t).const_mul _
      have h4_int : Integrable (fun ω ↦
          (2 * η / Real.sqrt a) * (rTraj (t + 1) ω * |⟪gradF (xTraj t ω) - G t ω, G t ω⟫|)) μ :=
        (hD_int t).const_mul _
      have hint := integral_mono (hlhs_int t) (((h1_int.add h2_int).add h3_int).add h4_int)
        (fun ω ↦ sgSav_surrogate_error_step_le hη ha hγ x₀
          (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) gradF
          (fun _ x ↦ hfa x _) hgrad t)
      have hint1 := integral_add ((h1_int.add h2_int).add h3_int) h4_int
      have hint2 := integral_add (h1_int.add h2_int) h3_int
      have hint3 := integral_add h1_int h2_int
      dsimp only [Pi.add_apply] at hint1 hint2 hint3
      rw [hint2, hint3, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul] at hint1
      exact hint.trans_eq hint1
    have hsum1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep_le t
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← integral_finset_sum_real _ _ fun t _ ↦ hr_sub_int t,
      ← integral_finset_sum_real _ _ fun t _ ↦ hcross_int t,
      ← integral_finset_sum_real _ _ fun t _ ↦ hrG_int t,
      ← integral_finset_sum_real _ _ fun t _ ↦ hD_int t] at hsum1
    have hc1 := mul_le_mul_of_nonneg_left htele_r (by positivity : 0 ≤ η * γ ^ 2 / Real.sqrt a)
    have hc2 := mul_le_mul_of_nonneg_left hcross_exp (by positivity : 0 ≤ η * γ / Real.sqrt a)
    have hc3 := mul_le_mul_of_nonneg_left hC_exp (by positivity : 0 ≤ 2 * η / Real.sqrt a)
    have hc4 := mul_le_mul_of_nonneg_left hD_exp (by positivity : 0 ≤ 2 * η / Real.sqrt a)
    linarith
  have hE_term : (L / 2) * η ^ 2 *
      ∫ ω, (∑ t ∈ Finset.range T, ρPrev (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2) ∂μ ≤
      (L / 2) * η ^ 2 * (2 * (f x₀ + c) * B / (a * η)) :=
    mul_le_mul_of_nonneg_left hE_exp (by have := hfSmooth.nonneg; positivity)
  have hcf_id : (f x₀ - fStar) +
      ((η * γ ^ 2 / Real.sqrt a) * Real.sqrt (f x₀ + c) +
        (η * γ / Real.sqrt a) * (Real.sqrt (B * T) * σ₀) +
        (2 * η / Real.sqrt a) * ((2 * B / η) * Real.sqrt (f x₀ + c)) +
        (2 * η / Real.sqrt a) * (Real.sqrt T * σ₀ *
          Real.sqrt (2 * (f x₀ + c) * B ^ 2 / (a * η)))) +
      (L / 2) * η ^ 2 * (2 * (f x₀ + c) * B / (a * η)) =
      η * sgSavConvCF η c a B γ σ₀ L (f x₀) fStar T := by
    unfold sgSavConvCF
    field_simp [hη.ne', ha.ne', hsqa.ne']
    ring
  linarith

/-- **Bounded-stochastic-gradient refinement** (recovering the exact paper `C_F` form when
`‖gEval x z‖ ≤ γ` and the `B / a` factor in `D` is tracked). -/
theorem sgSav_sum_weighted_grad_norm_sq_le_of_bounded_stochGrad {μ : Measure Ω}
    {η c a B γ σ₀ L fStar : ℝ} (hη : 0 < η) (ha : 0 < a) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ₀)
    (x₀ : E) (f : E → ℝ) (gradF : E → E) (fEval : E → Ξ → ℝ) (gEval : E → Ξ → E)
    (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval))
    (hfa : ∀ x z, a ≤ fEval x z + c) (hfB : ∀ x z, fEval x z + c ≤ B)
    (hfStar : ∀ x, fStar ≤ f x) (hgrad : ∀ x, ‖gradF x‖ ^ 2 ≤ γ ^ 2)
    (hgBound : ∀ x z, ‖gEval x z‖ ≤ γ)
    (hfSmooth : TauCeti.HasLipschitzGrad L f gradF)
    {ξ : ℕ → Ω → Ξ} (hIndep : iIndepFun ξ μ) (hξ : ∀ t, Measurable (ξ t))
    (hfUnbiased : ∀ t x, ∫ ω, fEval x (ξ t ω) ∂μ = f x)
    (hgUnbiased : ∀ t x, ∫ ω, gEval x (ξ t ω) ∂μ = gradF x)
    (hgInt : ∀ t x, Integrable (fun ω ↦ gEval x (ξ t ω)) μ)
    (hgVarInt : ∀ t x, Integrable (fun ω ↦ ‖gEval x (ξ t ω) - gradF x‖ ^ 2) μ)
    (hgVar : ∀ t x, ∫ ω, ‖gEval x (ξ t ω) - gradF x‖ ^ 2 ∂μ ≤ σ₀ ^ 2) (T : ℕ) :
    (η / Real.sqrt B) * (∑ t ∈ Finset.range T,
        ∫ ω, sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t *
          ‖gradF (sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω))
            (fun s x ↦ gEval x (ξ s ω)) t)‖ ^ 2 ∂μ) ≤
      η * ((f x₀ - fStar) / η +
        (γ ^ 2 / Real.sqrt a) * Real.sqrt (f x₀ + c) +
        4 * Real.sqrt (f x₀ + c) * B / (η * Real.sqrt a) +
        (2 / Real.sqrt a) * Real.sqrt T * σ₀ *
          Real.sqrt (2 * (f x₀ + c) * B / η * (B / a)) +
        L * (f x₀ + c) * B / a) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hgradMeas : Measurable gradF := hfSmooth.continuous_grad.measurable
  set xTraj : ℕ → Ω → E := fun t ω ↦
    sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
  set rTraj : ℕ → Ω → ℝ := fun t ω ↦
    sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
  set ρPrev : ℕ → Ω → ℝ := fun t ω ↦
    sgSavSurrogateRho η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
  set G : ℕ → Ω → E := fun t ω ↦ gEval (xTraj t ω) (ξ t ω)
  have hdesc := expected_surrogate_weighted_sum_le hη ha hγ x₀ f gradF fEval gEval hfEval hgEval
    hfa hfB hfStar hgrad hfSmooth hIndep hξ hgUnbiased hgInt hgVarInt hgVar T
  obtain ⟨hC_exp, hE_exp, hD_exp, _⟩ := expected_C_E_D_cross hη ha hγ hσ x₀ f gradF
    fEval gEval hfEval hgEval hgradMeas hfa hfB hgrad hIndep hξ hfUnbiased hgVarInt hgVar T
  obtain ⟨hr_sub_int, hrG_int, hD_int, hlhs_int, htele_r⟩ :=
    sgSav_stochTraj_error_integrables_and_tele hη ha hγ x₀ f gradF fEval gEval hfEval hgEval
      hgradMeas hfa hfB hgrad hIndep hξ hfUnbiased hgVarInt hgVar T
  have herr_sum : (∑ t ∈ Finset.range T,
      ∫ ω, η * (ρPrev t ω - ρPrev (t + 1) ω) * ⟪gradF (xTraj t ω), G t ω⟫ ∂μ) ≤
      (η * γ ^ 2 / Real.sqrt a) * Real.sqrt (f x₀ + c) +
        (2 * η / Real.sqrt a) * ((2 * B / η) * Real.sqrt (f x₀ + c)) +
        (2 * η / Real.sqrt a) * (Real.sqrt T * σ₀ *
          Real.sqrt (2 * (f x₀ + c) * B ^ 2 / (a * η))) := by
    have hstep_le : ∀ t,
        ∫ ω, η * (ρPrev t ω - ρPrev (t + 1) ω) * ⟪gradF (xTraj t ω), G t ω⟫ ∂μ ≤
        (η * γ ^ 2 / Real.sqrt a) * ∫ ω, (rTraj t ω - rTraj (t + 1) ω) ∂μ +
          (2 * η / Real.sqrt a) * ∫ ω, rTraj (t + 1) ω * ‖G t ω‖ ^ 2 ∂μ +
          (2 * η / Real.sqrt a) *
            ∫ ω, rTraj (t + 1) ω * |⟪gradF (xTraj t ω) - G t ω, G t ω⟫| ∂μ := by
      intro t
      have h1_int : Integrable (fun ω ↦
          (η * γ ^ 2 / Real.sqrt a) * (rTraj t ω - rTraj (t + 1) ω)) μ :=
        (hr_sub_int t).const_mul _
      have h2_int : Integrable (fun ω ↦
          (2 * η / Real.sqrt a) * (rTraj (t + 1) ω * ‖G t ω‖ ^ 2)) μ :=
        (hrG_int t).const_mul _
      have h3_int : Integrable (fun ω ↦
          (2 * η / Real.sqrt a) * (rTraj (t + 1) ω * |⟪gradF (xTraj t ω) - G t ω, G t ω⟫|)) μ :=
        (hD_int t).const_mul _
      have hint := integral_mono (hlhs_int t) ((h1_int.add h2_int).add h3_int)
        (fun ω ↦ sgSav_surrogate_error_step_le_of_bounded_stochGrad hη ha hγ x₀
          (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) gradF
          (fun _ x ↦ hfa x _) hgrad (fun _ x ↦ hgBound x _) t)
      have hint1 := integral_add (h1_int.add h2_int) h3_int
      dsimp only [Pi.add_apply] at hint1
      rw [integral_add h1_int h2_int,
        integral_const_mul, integral_const_mul, integral_const_mul] at hint1
      exact hint.trans_eq hint1
    have hsum1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep_le t
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← integral_finset_sum_real _ _ fun t _ ↦ hr_sub_int t,
      ← integral_finset_sum_real _ _ fun t _ ↦ hrG_int t,
      ← integral_finset_sum_real _ _ fun t _ ↦ hD_int t] at hsum1
    have hc1 := mul_le_mul_of_nonneg_left htele_r (by positivity : 0 ≤ η * γ ^ 2 / Real.sqrt a)
    have hc3 := mul_le_mul_of_nonneg_left hC_exp (by positivity : 0 ≤ 2 * η / Real.sqrt a)
    have hc4 := mul_le_mul_of_nonneg_left hD_exp (by positivity : 0 ≤ 2 * η / Real.sqrt a)
    linarith
  have hE_term : (L / 2) * η ^ 2 *
      ∫ ω, (∑ t ∈ Finset.range T, ρPrev (t + 1) ω ^ 2 * ‖G t ω‖ ^ 2) ∂μ ≤
      (L / 2) * η ^ 2 * (2 * (f x₀ + c) * B / (a * η)) :=
    mul_le_mul_of_nonneg_left hE_exp (by have := hfSmooth.nonneg; positivity)
  have hsqrt_eq : Real.sqrt (2 * (f x₀ + c) * B ^ 2 / (a * η)) =
      Real.sqrt (2 * (f x₀ + c) * B / η * (B / a)) := by congr 1; ring
  have hcf_id : (f x₀ - fStar) +
      ((η * γ ^ 2 / Real.sqrt a) * Real.sqrt (f x₀ + c) +
        (2 * η / Real.sqrt a) * ((2 * B / η) * Real.sqrt (f x₀ + c)) +
        (2 * η / Real.sqrt a) * (Real.sqrt T * σ₀ *
          Real.sqrt (2 * (f x₀ + c) * B ^ 2 / (a * η)))) +
      (L / 2) * η ^ 2 * (2 * (f x₀ + c) * B / (a * η)) =
      η * ((f x₀ - fStar) / η +
        (γ ^ 2 / Real.sqrt a) * Real.sqrt (f x₀ + c) +
        4 * Real.sqrt (f x₀ + c) * B / (η * Real.sqrt a) +
        (2 / Real.sqrt a) * Real.sqrt T * σ₀ *
          Real.sqrt (2 * (f x₀ + c) * B / η * (B / a)) +
        L * (f x₀ + c) * B / a) := by
    rw [hsqrt_eq]; field_simp [hη.ne', ha.ne', hsqa.ne']; ring
  linarith

end StageIExpected

end Papers.arxiv_2411_06573

end
