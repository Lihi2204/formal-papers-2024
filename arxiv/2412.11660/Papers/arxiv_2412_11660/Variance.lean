module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipanwita Thakur, Antonella Guzzo,
   Giancarlo Fortino, Sajal K. Das, "Non-Convex Optimization in Federated Learning via Variance
   Reduction and Adaptive Learning", arXiv:2412.11660, https://arxiv.org/abs/2412.11660.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11660.Lemma1
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Innovation Variance Bounds and Trajectory Orthogonality for `fedMVR`

Proves the concrete trajectory instantiation of **Lemma 1** (`main.tex:1307-1330`) and the
mini-batch variance estimates for the initial error `e_0`, global innovation `Z_{t+1}`, and
client-level innovation `ν_t^{(i)}` along the two-sided momentum trajectory `fedMVR`.

## Main results

* `Papers.arxiv_2412_11660.fedMVR_init_gradError_sq_le`: `𝔼‖e_0‖^2 ≤ σ^2 / (b E N)`.
* `Papers.arxiv_2412_11660.fedMVR_gradError_sq_succ`:
  `𝔼‖e_{t+1}‖^2 = (1 - β_t)^2 𝔼‖e_t‖^2 + 𝔼‖Z_{t+1}‖^2`.
* `Papers.arxiv_2412_11660.fedMVR_innovation_sq_le_local`,
  `Papers.arxiv_2412_11660.fedMVR_innovation_sq_le_sync`:
  expected squared-norm bounds for `Z_{t+1}` on local and synchronization steps.
* `Papers.arxiv_2412_11660.fedMVR_client_innovation_sq_le_local`:
  client-averaged expected squared-norm bound for `ν_t^{(i)}` on local steps.
-/

public section

open MeasureTheory Finset Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_11660

section FedMVRVariance

variable {T N b E : ℕ} {V Ξ : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [MeasurableSpace Ξ]

/-- Single-client mini-batch STORM innovation at step `t → t + 1` given current state `st`
and fresh step draw `z`:
`ν_t^{(i)} = (ĝ_i(ω_{t+1}^{(i)}) - ∇ F_i(ω_{t+1}^{(i)})) -`
`(1 - β) • (ĝ_i(ω_t^{(i)}) - ∇ F_i(ω_t^{(i)}))`. -/
@[expose]
noncomputable def clientInnovation (hE : 0 < E) (P : FedProblem N V Ξ)
    (η β : ℝ) (t : ℕ) (st : FedMVRState N V) (z : StepDraw N (b * E) Ξ) (i : Fin N) : V :=
  let xNext := (fedMVRStep hE P.stochGrad η β t st z).iter i
  let xPrev := st.iter i
  if (t + 1) % E = 0 then
    (batchGrad P.stochGrad i (b * E) le_rfl xNext z - P.grad i xNext) -
      (1 - β) • (batchGrad P.stochGrad i (b * E) le_rfl xPrev z - P.grad i xPrev)
  else
    (batchGrad P.stochGrad i b (Nat.le_mul_of_pos_right b hE) xNext z - P.grad i xNext) -
      (1 - β) • (batchGrad P.stochGrad i b (Nat.le_mul_of_pos_right b hE) xPrev z - P.grad i xPrev)

/-- Global averaged STORM innovation `Z_{t+1} = (1 / N) ∑_i ν_t^{(i)}`. -/
@[expose]
noncomputable def globalInnovation (hE : 0 < E) (P : FedProblem N V Ξ)
    (η β : ℝ) (t : ℕ) (st : FedMVRState N V) (z : StepDraw N (b * E) Ξ) : V :=
  clientAvg fun i ↦ clientInnovation hE P η β t st z i

/-- Algebraic recursion for the global gradient error:
`e_{t+1} = (1 - β_t) e_t + Z_{t+1}`. -/
theorem gradError_fedMVRStep (hE : 0 < E) (P : FedProblem N V Ξ)
    (η β : ℝ) (t : ℕ) (st : FedMVRState N V) (z : StepDraw N (b * E) Ξ) :
    gradError P.grad (fedMVRStep hE P.stochGrad η β t st z) =
      (1 - β) • gradError P.grad st + globalInnovation hE P η β t st z := by
  rw [gradError_eq, gradError_eq, avgTrueGrad_eq, avgTrueGrad_eq]
  unfold globalInnovation clientInnovation
  rw [avgMom_fedMVRStep P.hN hE P.stochGrad η β t st z, smul_sub, ← clientAvg_smul]
  dsimp only
  rw [add_sub_assoc, ← clientAvg_sub, sub_add_eq_add_sub, add_sub_assoc, ← clientAvg_sub]
  congr 1
  congr 1
  ext i
  by_cases hsync : (t + 1) % E = 0 <;> simp only [hsync, ↓reduceIte, smul_sub] <;> abel

/-- Single-sample centered STORM innovation for client `i` moving from `xPrev` to `xNext`. -/
private noncomputable def sampleInnov (P : FedProblem N V Ξ) (β : ℝ) (i : Fin N)
    (xNext xPrev : V) (x : Ξ) : V :=
  (P.stochGrad i xNext x - P.grad i xNext) - (1 - β) • (P.stochGrad i xPrev x - P.grad i xPrev)

/-- Each `sampleInnov` has mean zero under `P.dist i`. -/
private theorem integral_sampleInnov (P : FedProblem N V Ξ) (β : ℝ) (i : Fin N) (xNext xPrev : V) :
    ∫ x, sampleInnov P β i xNext xPrev x ∂P.dist i = 0 := by
  have _ := P.isProb i
  have hmeas : ∀ y, Measurable (P.stochGrad i y) := fun y ↦
    (P.meas_stochGrad i).comp (measurable_const.prodMk measurable_id)
  have hint : ∀ y, Integrable (P.stochGrad i y) (P.dist i) := fun y ↦
    integrable_of_measurable_bounded (hmeas y) (P.boundedGrad i y)
  have h1 : ∫ x, (P.stochGrad i xNext x - P.grad i xNext) ∂P.dist i = 0 := by
    rw [integral_sub (hint xNext) (integrable_const _), P.unbiased i xNext,
      integral_const, probReal_univ, one_smul, sub_self]
  have h2 : ∫ x, (P.stochGrad i xPrev x - P.grad i xPrev) ∂P.dist i = 0 := by
    rw [integral_sub (hint xPrev) (integrable_const _), P.unbiased i xPrev,
      integral_const, probReal_univ, one_smul, sub_self]
  have hsub1 : Integrable (fun x ↦ P.stochGrad i xNext x - P.grad i xNext) (P.dist i) :=
    (hint xNext).sub (integrable_const _)
  have hsub2 : Integrable (fun x ↦ (1 - β) • (P.stochGrad i xPrev x - P.grad i xPrev))
      (P.dist i) :=
    ((hint xPrev).sub (integrable_const _)).smul (1 - β)
  unfold sampleInnov
  rw [integral_sub hsub1 hsub2, integral_smul, h1, h2, smul_zero, sub_self]

/-- Algebraic expansion of a mini-batch STORM innovation into a sum of `sampleInnov` terms. -/
private lemma batchGrad_sampleInnov_eq {B m : ℕ} (hm0 : 0 < m) (hm : m ≤ B)
    (P : FedProblem N V Ξ) (β : ℝ) (i : Fin N) (xNext xPrev : V) (z : StepDraw N B Ξ) :
    (batchGrad P.stochGrad i m hm xNext z - P.grad i xNext) -
      (1 - β) • (batchGrad P.stochGrad i m hm xPrev z - P.grad i xPrev) =
      ((m : ℝ)⁻¹) • ∑ r : Fin m, sampleInnov P β i xNext xPrev (z (i, Fin.castLE hm r)) := by
  have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hconst : ∀ v : V, ((m : ℝ)⁻¹) • ∑ _r : Fin m, v = v := fun v ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ m v,
      smul_smul, inv_mul_cancel₀ hmpos, one_smul]
  have hpair : ∀ y : V,
      batchGrad P.stochGrad i m hm y z - P.grad i y =
        ((m : ℝ)⁻¹) • ∑ r : Fin m, (P.stochGrad i y (z (i, Fin.castLE hm r)) - P.grad i y) := by
    intro y
    rw [batchGrad_eq]
    conv_lhs => rhs; rw [← hconst (P.grad i y)]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  rw [hpair xNext, hpair xPrev, smul_comm (1 - β) ((m : ℝ)⁻¹), ← smul_sub, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  rfl

/-- Single-sample variance bound for `sampleInnov`:
`∫ ‖sampleInnov P β i xNext xPrev x‖^2 ∂D_i ≤ 2 β^2 σ^2 + 2 L^2 ‖xNext - xPrev‖^2`. -/
private theorem integral_norm_sampleInnov_sq_le (P : FedProblem N V Ξ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (i : Fin N) (xNext xPrev : V) :
    ∫ x, ‖sampleInnov P β i xNext xPrev x‖ ^ 2 ∂P.dist i ≤
      2 * β ^ 2 * P.σ ^ 2 + 2 * P.L ^ 2 * ‖xNext - xPrev‖ ^ 2 := by
  have _ := P.isProb i
  have hmeas : ∀ y, Measurable (P.stochGrad i y) := fun y ↦
    (P.meas_stochGrad i).comp (measurable_const.prodMk measurable_id)
  have hdecomp : ∀ x : Ξ,
      sampleInnov P β i xNext xPrev x =
        β • (P.stochGrad i xNext x - P.grad i xNext) +
        (1 - β) • ((P.stochGrad i xNext x - P.stochGrad i xPrev x) -
          (P.grad i xNext - P.grad i xPrev)) := fun x ↦ by
    unfold sampleInnov
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have hpw : ∀ x : Ξ,
      ‖sampleInnov P β i xNext xPrev x‖ ^ 2 ≤
        2 * β ^ 2 * ‖P.stochGrad i xNext x - P.grad i xNext‖ ^ 2 +
        2 * (1 - β) ^ 2 *
          ‖(P.stochGrad i xNext x - P.stochGrad i xPrev x) -
            (P.grad i xNext - P.grad i xPrev)‖ ^ 2 := fun x ↦ by
    rw [hdecomp x]
    have h2ab : ∀ u v : V, ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v ↦ by
      have h1 := norm_add_sq_real u v
      have h2 := norm_sub_sq_real u v
      nlinarith [sq_nonneg ‖u - v‖]
    have hle := h2ab (β • (P.stochGrad i xNext x - P.grad i xNext))
      ((1 - β) • ((P.stochGrad i xNext x - P.stochGrad i xPrev x) -
        (P.grad i xNext - P.grad i xPrev)))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs] at hle
    linarith
  have hint_fn : ∀ (f : Ξ → V), Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
      Integrable (fun x ↦ ‖f x‖ ^ 2) (P.dist i) := fun f hf ⟨C, hC⟩ ↦ by
    refine integrable_of_measurable_bounded ((hf.norm).pow_const 2) (C := (max C 0) ^ 2) fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hC x).trans (le_max_left _ _)) 2
  have hA_int : Integrable (fun x ↦ ‖P.stochGrad i xNext x - P.grad i xNext‖ ^ 2) (P.dist i) :=
    hint_fn _ ((hmeas xNext).sub measurable_const)
      ⟨P.G + ‖P.grad i xNext‖, fun x ↦ (norm_sub_le _ _).trans
        (add_le_add (P.boundedGrad i xNext x) le_rfl)⟩
  have hB_int : Integrable (fun x ↦
      ‖(P.stochGrad i xNext x - P.stochGrad i xPrev x) -
        (P.grad i xNext - P.grad i xPrev)‖ ^ 2) (P.dist i) :=
    hint_fn _ (((hmeas xNext).sub (hmeas xPrev)).sub measurable_const)
      ⟨P.G + P.G + ‖P.grad i xNext - P.grad i xPrev‖, fun x ↦
        (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (P.boundedGrad i xNext x) (P.boundedGrad i xPrev x))) le_rfl)⟩
  have hS_int : Integrable (fun x ↦ ‖sampleInnov P β i xNext xPrev x‖ ^ 2) (P.dist i) :=
    hint_fn _ (((hmeas xNext).sub measurable_const).sub
        (((hmeas xPrev).sub measurable_const).const_smul (1 - β)))
      ⟨(P.G + ‖P.grad i xNext‖) + |1 - β| * (P.G + ‖P.grad i xPrev‖), fun x ↦ by
        unfold sampleInnov
        refine (norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (P.boundedGrad i xNext x) le_rfl)) ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add (P.boundedGrad i xPrev x) le_rfl)) (abs_nonneg _)⟩
  have hdiff_int : Integrable (fun x ↦ P.stochGrad i xNext x - P.stochGrad i xPrev x) (P.dist i) :=
    integrable_of_measurable_bounded ((hmeas xNext).sub (hmeas xPrev))
      (C := P.G + P.G) fun x ↦ (norm_sub_le _ _).trans
        (add_le_add (P.boundedGrad i xNext x) (P.boundedGrad i xPrev x))
  have hdiff_sq_int : Integrable (fun x ↦ ‖P.stochGrad i xNext x - P.stochGrad i xPrev x‖ ^ 2)
      (P.dist i) :=
    hint_fn _ ((hmeas xNext).sub (hmeas xPrev))
      ⟨P.G + P.G, fun x ↦ (norm_sub_le _ _).trans
        (add_le_add (P.boundedGrad i xNext x) (P.boundedGrad i xPrev x))⟩
  have hdiff_mean : ∫ x, (P.stochGrad i xNext x - P.stochGrad i xPrev x) ∂P.dist i =
      P.grad i xNext - P.grad i xPrev := by
    rw [integral_sub
      (integrable_of_measurable_bounded (hmeas xNext) (P.boundedGrad i xNext))
      (integrable_of_measurable_bounded (hmeas xPrev) (P.boundedGrad i xPrev)),
      P.unbiased i xNext, P.unbiased i xPrev]
  have hB_le :
      ∫ x, ‖(P.stochGrad i xNext x - P.stochGrad i xPrev x) -
          (P.grad i xNext - P.grad i xPrev)‖ ^ 2 ∂P.dist i ≤
        P.L ^ 2 * ‖xNext - xPrev‖ ^ 2 := by
    rw [← hdiff_mean]
    exact (integral_norm_sub_mean_sq_le hdiff_int hdiff_sq_int).trans ((P.msSmooth i).2 xNext xPrev)
  have h1mβ_sq : (1 - β) ^ 2 ≤ 1 := by nlinarith
  calc
    ∫ x, ‖sampleInnov P β i xNext xPrev x‖ ^ 2 ∂P.dist i
        ≤ ∫ x, (2 * β ^ 2 * ‖P.stochGrad i xNext x - P.grad i xNext‖ ^ 2 +
            2 * (1 - β) ^ 2 *
              ‖(P.stochGrad i xNext x - P.stochGrad i xPrev x) -
                (P.grad i xNext - P.grad i xPrev)‖ ^ 2) ∂P.dist i :=
          integral_mono hS_int ((hA_int.const_mul _).add (hB_int.const_mul _)) hpw
    _ = 2 * β ^ 2 * ∫ x, ‖P.stochGrad i xNext x - P.grad i xNext‖ ^ 2 ∂P.dist i +
          2 * (1 - β) ^ 2 * ∫ x, ‖(P.stochGrad i xNext x - P.stochGrad i xPrev x) -
            (P.grad i xNext - P.grad i xPrev)‖ ^ 2 ∂P.dist i := by
          rw [integral_add (hA_int.const_mul _) (hB_int.const_mul _),
            integral_const_mul, integral_const_mul]
    _ ≤ 2 * β ^ 2 * P.σ ^ 2 + 2 * (1 - β) ^ 2 * (P.L ^ 2 * ‖xNext - xPrev‖ ^ 2) := by
          gcongr
          exact P.boundedVar i xNext
    _ ≤ 2 * β ^ 2 * P.σ ^ 2 + 2 * 1 * (P.L ^ 2 * ‖xNext - xPrev‖ ^ 2) := by gcongr
    _ = 2 * β ^ 2 * P.σ ^ 2 + 2 * P.L ^ 2 * ‖xNext - xPrev‖ ^ 2 := by ring

/-- Integrability of `clientInnovation` as a function of the fresh step draw `z`. -/
theorem integrable_clientInnovation_draw (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    (η β : ℝ) (t : ℕ) (st : FedMVRState N V) (z0 : StepDraw N (b * E) Ξ) (i : Fin N) :
    Integrable (fun z ↦ clientInnovation (b := b) hE P η β t st z i)
      (stepMeasure (B := b * E) P.dist) := by
  have _ := P.isProb
  have _ := isProbabilityMeasure_stepMeasure (B := b * E) (D := P.dist)
  have hindep : ∀ z, (fedMVRStep hE P.stochGrad η β t st z).iter i =
      (fedMVRStep hE P.stochGrad η β t st z0).iter i := fun z ↦
    congrFun (iter_fedMVRStep_indep_draw hE P.stochGrad η β t st z z0) i
  let xNext := (fedMVRStep hE P.stochGrad η β t st z0).iter i
  have hmeas : Measurable (fun z ↦ clientInnovation (b := b) hE P η β t st z i) := by
    unfold clientInnovation
    simp_rw [hindep]
    by_cases hsync : (t + 1) % E = 0
    · simp only [hsync, ↓reduceIte]
      exact ((measurable_batchGrad le_rfl P.meas_stochGrad i measurable_const measurable_id).sub
          measurable_const).sub
        (((measurable_batchGrad le_rfl P.meas_stochGrad i measurable_const measurable_id).sub
          measurable_const).const_smul _)
    · simp only [hsync, ↓reduceIte]
      exact ((measurable_batchGrad (Nat.le_mul_of_pos_right b hE) P.meas_stochGrad i
          measurable_const measurable_id).sub measurable_const).sub
        (((measurable_batchGrad (Nat.le_mul_of_pos_right b hE) P.meas_stochGrad i
          measurable_const measurable_id).sub measurable_const).const_smul _)
  refine integrable_of_measurable_bounded hmeas
    (C := (P.G + ‖P.grad i xNext‖) + |1 - β| * (P.G + ‖P.grad i (st.iter i)‖)) fun z ↦ ?_
  unfold clientInnovation
  simp_rw [hindep]
  by_cases hsync : (t + 1) % E = 0
  · simp only [hsync, ↓reduceIte]
    refine (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans
        (add_le_add (norm_batchGrad_le (Nat.mul_pos hb hE) le_rfl P.boundedGrad i _ z) le_rfl))
      ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (norm_batchGrad_le (Nat.mul_pos hb hE) le_rfl P.boundedGrad i _ z) le_rfl))
      (abs_nonneg _)
  · simp only [hsync, ↓reduceIte]
    refine (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans
        (add_le_add (norm_batchGrad_le hb (Nat.le_mul_of_pos_right b hE) P.boundedGrad i _ z)
          le_rfl)) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (norm_batchGrad_le hb (Nat.le_mul_of_pos_right b hE) P.boundedGrad i _ z)
        le_rfl)) (abs_nonneg _)

/-- Fixed-state conditional mean of `clientInnovation` over the fresh draw `z` is zero. -/
theorem integral_clientInnovation_eq_zero (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    (η β : ℝ) (t : ℕ) (st : FedMVRState N V) (z0 : StepDraw N (b * E) Ξ) (i : Fin N) :
    ∫ z, clientInnovation (b := b) hE P η β t st z i ∂stepMeasure (B := b * E) P.dist = 0 := by
  have _ := P.isProb
  have _ := isProbabilityMeasure_stepMeasure (B := b * E) (D := P.dist)
  have hindep : ∀ z, (fedMVRStep hE P.stochGrad η β t st z).iter i =
      (fedMVRStep hE P.stochGrad η β t st z0).iter i := fun z ↦
    congrFun (iter_fedMVRStep_indep_draw hE P.stochGrad η β t st z z0) i
  let xNext := (fedMVRStep hE P.stochGrad η β t st z0).iter i
  let xPrev := st.iter i
  have hsingle : ∀ (m : ℕ) (hm0 : 0 < m) (hm : m ≤ b * E),
      ∫ z, ((batchGrad P.stochGrad i m hm xNext z - P.grad i xNext) -
          (1 - β) • (batchGrad P.stochGrad i m hm xPrev z - P.grad i xPrev))
        ∂stepMeasure (B := b * E) P.dist = 0 := by
    intro m hm0 hm
    have hrewrite : ∀ z : StepDraw N (b * E) Ξ,
        (batchGrad P.stochGrad i m hm xNext z - P.grad i xNext) -
          (1 - β) • (batchGrad P.stochGrad i m hm xPrev z - P.grad i xPrev) =
          ((m : ℝ)⁻¹) • ∑ r : Fin m, sampleInnov P β i xNext xPrev (z (i, Fin.castLE hm r)) :=
      fun z ↦ batchGrad_sampleInnov_eq hm0 hm P β i xNext xPrev z
    simp_rw [hrewrite]
    rw [integral_smul]
    have hmeas_s : Measurable (sampleInnov P β i xNext xPrev) :=
      (((P.meas_stochGrad i).comp (measurable_const.prodMk measurable_id)).sub measurable_const).sub
        ((((P.meas_stochGrad i).comp (measurable_const.prodMk measurable_id)).sub
          measurable_const).const_smul (1 - β))
    have hint_r : ∀ r : Fin m,
        Integrable (fun z : StepDraw N (b * E) Ξ ↦
          sampleInnov P β i xNext xPrev (z (i, Fin.castLE hm r)))
          (stepMeasure (B := b * E) P.dist) := fun r ↦ by
      refine integrable_of_measurable_bounded
        (hmeas_s.comp (measurable_pi_apply (i, Fin.castLE hm r)))
        (C := (P.G + ‖P.grad i xNext‖) + |1 - β| * (P.G + ‖P.grad i xPrev‖)) fun z ↦ ?_
      unfold sampleInnov
      refine (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (P.boundedGrad i xNext _) le_rfl)) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (P.boundedGrad i xPrev _) le_rfl)) (abs_nonneg _)
    rw [integral_finsetSum Finset.univ fun r _ ↦ hint_r r]
    have h0 : ∀ r : Fin m,
        ∫ z, sampleInnov P β i xNext xPrev (z (i, Fin.castLE hm r))
          ∂stepMeasure (B := b * E) P.dist = 0 := fun r ↦ by
      rw [stepMeasure_eq,
        integral_eval_pi (fun p : Fin N × Fin (b * E) ↦ P.dist p.1) (i, Fin.castLE hm r)
          hmeas_s.aestronglyMeasurable]
      exact integral_sampleInnov P β i xNext xPrev
    simp [h0]
  unfold clientInnovation
  simp_rw [hindep]
  by_cases hsync : (t + 1) % E = 0
  · simp only [hsync, ↓reduceIte]
    exact hsingle (b * E) (Nat.mul_pos hb hE) le_rfl
  · simp only [hsync, ↓reduceIte]
    exact hsingle b hb (Nat.le_mul_of_pos_right b hE)

/-- Fixed-state conditional mean of `globalInnovation` over the fresh draw `z` is zero. -/
theorem integral_globalInnovation_eq_zero (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    (η β : ℝ) (t : ℕ) (st : FedMVRState N V) (z0 : StepDraw N (b * E) Ξ) :
    ∫ z, globalInnovation (b := b) hE P η β t st z ∂stepMeasure (B := b * E) P.dist = 0 := by
  unfold globalInnovation
  simp_rw [clientAvg_eq]
  rw [integral_smul,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_clientInnovation_draw hE hb P η β t st z0 i]
  simp [integral_clientInnovation_eq_zero hE hb P η β t st z0]

/-- Fixed-state second moment bound for `globalInnovation`. -/
theorem integral_norm_globalInnovation_sq_le (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (t : ℕ) (st : FedMVRState N V)
    (z0 : StepDraw N (b * E) Ξ) :
    let m := if (t + 1) % E = 0 then b * E else b
    ∫ z, ‖globalInnovation (b := b) hE P η β t st z‖ ^ 2 ∂stepMeasure (B := b * E) P.dist ≤
      2 * β ^ 2 * P.σ ^ 2 / ((m : ℝ) * (N : ℝ)) +
        2 * P.L ^ 2 / ((m : ℝ) * (N : ℝ)) *
          (((N : ℝ)⁻¹) * ∑ i : Fin N,
            ‖(fedMVRStep hE P.stochGrad η β t st z0).iter i - st.iter i‖ ^ 2) := by
  intro m
  have _ := P.isProb
  have hm0 : 0 < m := by
    dsimp only [m]; split_ifs
    · exact Nat.mul_pos hb hE
    · exact hb
  have hm_le : m ≤ b * E := by
    dsimp only [m]; split_ifs
    · exact le_rfl
    · exact Nat.le_mul_of_pos_right b hE
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr P.hN
  have hindep : ∀ z i, (fedMVRStep hE P.stochGrad η β t st z).iter i =
      (fedMVRStep hE P.stochGrad η β t st z0).iter i := fun z i ↦
    congrFun (iter_fedMVRStep_indep_draw hE P.stochGrad η β t st z z0) i
  let xNext : Fin N → V := (fedMVRStep hE P.stochGrad η β t st z0).iter
  let S : Finset (Fin N × Fin (b * E)) :=
    Finset.univ.filter (fun p : Fin N × Fin (b * E) ↦ (p.2 : ℕ) < m)
  let h : (Fin N × Fin (b * E)) → Ξ → V :=
    fun p x ↦ sampleInnov P β p.1 (xNext p.1) (st.iter p.1) x
  have hEq : ∀ z : StepDraw N (b * E) Ξ,
      globalInnovation (b := b) hE P η β t st z =
        (((N : ℝ) * (m : ℝ))⁻¹) • ∑ p ∈ S, h p (z p) := by
    intro z
    have hclient : ∀ i : Fin N,
        clientInnovation (b := b) hE P η β t st z i =
          ((m : ℝ)⁻¹) • ∑ r : Fin m, sampleInnov P β i (xNext i) (st.iter i)
            (z (i, Fin.castLE hm_le r)) := by
      intro i
      unfold clientInnovation
      simp_rw [hindep z i]
      by_cases hsync : (t + 1) % E = 0
      · simp only [hsync, ↓reduceIte]
        rw [batchGrad_sampleInnov_eq (Nat.mul_pos hb hE) le_rfl P β i (xNext i) (st.iter i) z]
        have hm_eq : m = b * E := by simp [m, hsync]
        congr 1
        · rw [hm_eq]
        · refine Finset.sum_nbij' (fun r : Fin (b * E) ↦ ⟨r.1, by omega⟩)
            (fun r : Fin m ↦ ⟨r.1, by omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _; exact Finset.mem_univ _
          · intro r _; exact Fin.ext rfl
          · intro r _; exact Fin.ext rfl
          · intro r _; rfl
      · simp only [hsync, ↓reduceIte]
        rw [batchGrad_sampleInnov_eq hb (Nat.le_mul_of_pos_right b hE) P β i (xNext i)
          (st.iter i) z]
        have hm_eq : m = b := by simp [m, hsync]
        congr 1
        · rw [hm_eq]
        · refine Finset.sum_nbij' (fun r : Fin b ↦ ⟨r.1, by omega⟩)
            (fun r : Fin m ↦ ⟨r.1, by omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _; exact Finset.mem_univ _
          · intro r _; exact Fin.ext rfl
          · intro r _; exact Fin.ext rfl
          · intro r _; rfl
    unfold globalInnovation
    rw [clientAvg_eq]
    simp_rw [hclient]
    rw [← Finset.smul_sum, smul_smul, ← mul_inv]
    congr 1
    have hprod : (∑ p : Fin N × Fin m,
        sampleInnov P β p.1 (xNext p.1) (st.iter p.1) (z (p.1, Fin.castLE hm_le p.2))) =
        ∑ i : Fin N, ∑ r : Fin m,
          sampleInnov P β i (xNext i) (st.iter i) (z (i, Fin.castLE hm_le r)) :=
      Fintype.sum_prod_type _
    rw [← hprod]
    refine Finset.sum_nbij' (fun p : Fin N × Fin m ↦ (p.1, Fin.castLE hm_le p.2))
      (fun p : Fin N × Fin (b * E) ↦
        if hp : (p.2 : ℕ) < m then (p.1, ⟨p.2.1, hp⟩) else (p.1, ⟨0, hm0⟩))
      ?_ ?_ ?_ ?_ ?_
    · intro ⟨i, r⟩ _; simp [S, Fin.is_lt]
    · intro ⟨i, r⟩ _; simp
    · intro ⟨i, r⟩ _; simp [Fin.is_lt]
    · intro ⟨i, r⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · intro ⟨i, r⟩ _; rfl
  have hmeas_h : ∀ p, Measurable (h p) := fun p ↦
    (((P.meas_stochGrad p.1).comp (measurable_const.prodMk measurable_id)).sub measurable_const).sub
      ((((P.meas_stochGrad p.1).comp (measurable_const.prodMk measurable_id)).sub
        measurable_const).const_smul (1 - β))
  have hbdd_h : ∀ p, ∃ C : ℝ, ∀ x, ‖h p x‖ ≤ C := fun p ↦
    ⟨(P.G + ‖P.grad p.1 (xNext p.1)‖) + |1 - β| * (P.G + ‖P.grad p.1 (st.iter p.1)‖), fun x ↦ by
      unfold h sampleInnov
      refine (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (P.boundedGrad p.1 _ x) le_rfl)) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (P.boundedGrad p.1 _ x) le_rfl)) (abs_nonneg _)⟩
  have hzero_h : ∀ p ∈ S, ∫ x, h p x ∂P.dist p.1 = 0 := fun p _ ↦
    integral_sampleInnov P β p.1 (xNext p.1) (st.iter p.1)
  have hpi := integral_norm_sum_sq_pi (fun p : Fin N × Fin (b * E) ↦ P.dist p.1) S h
    hmeas_h hbdd_h hzero_h
  have hnorm_eq : ∀ z : StepDraw N (b * E) Ξ,
      ‖globalInnovation (b := b) hE P η β t st z‖ ^ 2 =
        (((N : ℝ) * (m : ℝ))⁻¹) ^ 2 * ‖∑ p ∈ S, h p (z p)‖ ^ 2 := fun z ↦ by
    rw [hEq z, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  simp_rw [hnorm_eq]
  rw [integral_const_mul, stepMeasure_eq, hpi]
  have hsum_le :
      ∑ p ∈ S, ∫ x, ‖h p x‖ ^ 2 ∂P.dist p.1 ≤
        ∑ p ∈ S, (2 * β ^ 2 * P.σ ^ 2 + 2 * P.L ^ 2 * ‖xNext p.1 - st.iter p.1‖ ^ 2) :=
    Finset.sum_le_sum fun p _ ↦
      integral_norm_sampleInnov_sq_le P hβ0 hβ1 p.1 (xNext p.1) (st.iter p.1)
  have hsum_eval :
      ∑ p ∈ S, (2 * β ^ 2 * P.σ ^ 2 + 2 * P.L ^ 2 * ‖xNext p.1 - st.iter p.1‖ ^ 2) =
        (m : ℝ) * ∑ i : Fin N, (2 * β ^ 2 * P.σ ^ 2 + 2 * P.L ^ 2 * ‖xNext i - st.iter i‖ ^ 2) := by
    have hbij :
        ∑ p ∈ S, (2 * β ^ 2 * P.σ ^ 2 + 2 * P.L ^ 2 * ‖xNext p.1 - st.iter p.1‖ ^ 2) =
          ∑ p : Fin N × Fin m,
            (2 * β ^ 2 * P.σ ^ 2 + 2 * P.L ^ 2 * ‖xNext p.1 - st.iter p.1‖ ^ 2) := by
      symm
      refine Finset.sum_nbij' (fun p : Fin N × Fin m ↦ (p.1, Fin.castLE hm_le p.2))
        (fun p : Fin N × Fin (b * E) ↦
          if hp : (p.2 : ℕ) < m then (p.1, ⟨p.2.1, hp⟩) else (p.1, ⟨0, hm0⟩))
        ?_ ?_ ?_ ?_ ?_
      · intro ⟨i, r⟩ _; simp [S, Fin.is_lt]
      · intro ⟨i, r⟩ _; simp
      · intro ⟨i, r⟩ _; simp [Fin.is_lt]
      · intro ⟨i, r⟩ hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp]
      · intro ⟨i, r⟩ _; rfl
    rw [hbij, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  calc
    (((N : ℝ) * (m : ℝ))⁻¹) ^ 2 * ∑ p ∈ S, ∫ x, ‖h p x‖ ^ 2 ∂P.dist p.1
        ≤ (((N : ℝ) * (m : ℝ))⁻¹) ^ 2 *
            ((m : ℝ) * ∑ i : Fin N,
              (2 * β ^ 2 * P.σ ^ 2 + 2 * P.L ^ 2 * ‖xNext i - st.iter i‖ ^ 2)) := by
          rw [← hsum_eval]
          exact mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = 2 * β ^ 2 * P.σ ^ 2 / ((m : ℝ) * (N : ℝ)) +
          2 * P.L ^ 2 / ((m : ℝ) * (N : ℝ)) *
            (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖xNext i - st.iter i‖ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          field_simp [hNpos.ne', hmpos.ne']

/-- Fixed-state per-client second moment bound for `clientInnovation` on a local step. -/
theorem integral_norm_clientInnovation_sq_le_local (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {t : ℕ} (hloc : (t + 1) % E ≠ 0)
    (st : FedMVRState N V) (z0 : StepDraw N (b * E) Ξ) (i : Fin N) :
    ∫ z, ‖clientInnovation (b := b) hE P η β t st z i‖ ^ 2 ∂stepMeasure (B := b * E) P.dist ≤
      2 * β ^ 2 * P.σ ^ 2 / (b : ℝ) +
        2 * P.L ^ 2 / (b : ℝ) *
          ‖(fedMVRStep hE P.stochGrad η β t st z0).iter i - st.iter i‖ ^ 2 := by
  have _ := P.isProb
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hble : b ≤ b * E := Nat.le_mul_of_pos_right b hE
  have hindep : ∀ z, (fedMVRStep hE P.stochGrad η β t st z).iter i =
      (fedMVRStep hE P.stochGrad η β t st z0).iter i := fun z ↦
    congrFun (iter_fedMVRStep_indep_draw hE P.stochGrad η β t st z z0) i
  let xNext := (fedMVRStep hE P.stochGrad η β t st z0).iter i
  let S : Finset (Fin N × Fin (b * E)) :=
    Finset.univ.filter (fun p : Fin N × Fin (b * E) ↦ p.1 = i ∧ (p.2 : ℕ) < b)
  let h : (Fin N × Fin (b * E)) → Ξ → V :=
    fun _ x ↦ sampleInnov P β i xNext (st.iter i) x
  have hEq : ∀ z : StepDraw N (b * E) Ξ,
      clientInnovation (b := b) hE P η β t st z i =
        ((b : ℝ)⁻¹) • ∑ p ∈ S, h p (z p) := by
    intro z
    unfold clientInnovation
    simp only [hloc, ↓reduceIte, hindep z]
    rw [batchGrad_sampleInnov_eq hb hble P β i xNext (st.iter i) z]
    congr 1
    refine Finset.sum_nbij' (fun r : Fin b ↦ (i, Fin.castLE hble r))
      (fun p : Fin N × Fin (b * E) ↦ if hp : (p.2 : ℕ) < b then ⟨p.2.1, hp⟩ else ⟨0, hb⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro r _; simp [S, Fin.is_lt]
    · intro p _; simp
    · intro r _; simp [Fin.is_lt]
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Prod.ext hp.1.symm (Fin.ext (by simp [hp.2]))
    · intro r _; rfl
  have hmeas_h : ∀ p, Measurable (h p) := fun _ ↦
    (((P.meas_stochGrad i).comp (measurable_const.prodMk measurable_id)).sub measurable_const).sub
      ((((P.meas_stochGrad i).comp (measurable_const.prodMk measurable_id)).sub
        measurable_const).const_smul (1 - β))
  have hbdd_h : ∀ p, ∃ C : ℝ, ∀ x, ‖h p x‖ ≤ C := fun _ ↦
    ⟨(P.G + ‖P.grad i xNext‖) + |1 - β| * (P.G + ‖P.grad i (st.iter i)‖), fun x ↦ by
      unfold h sampleInnov
      refine (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (P.boundedGrad i _ x) le_rfl)) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (P.boundedGrad i _ x) le_rfl)) (abs_nonneg _)⟩
  have hzero_h : ∀ p ∈ S, ∫ x, h p x ∂P.dist p.1 = 0 := fun p hp ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp.1]
    exact integral_sampleInnov P β i xNext (st.iter i)
  have hpi := integral_norm_sum_sq_pi (fun p : Fin N × Fin (b * E) ↦ P.dist p.1) S h
    hmeas_h hbdd_h hzero_h
  have hnorm_eq : ∀ z : StepDraw N (b * E) Ξ,
      ‖clientInnovation (b := b) hE P η β t st z i‖ ^ 2 =
        ((b : ℝ)⁻¹) ^ 2 * ‖∑ p ∈ S, h p (z p)‖ ^ 2 := fun z ↦ by
    rw [hEq z, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le), mul_pow]
  simp_rw [hnorm_eq]
  rw [integral_const_mul, stepMeasure_eq, hpi]
  have hcardS : S.card = b := by
    have hbij : S.card = (Finset.univ : Finset (Fin b)).card := by
      symm
      refine Finset.card_bij (fun (r : Fin b) _ ↦ (i, Fin.castLE hble r)) ?_ ?_ ?_
      · intro r _; simp [S, Fin.is_lt]
      · intro r1 _ r2 _ heq
        exact Fin.ext (congrArg (fun p : Fin N × Fin (b * E) ↦ (p.2 : ℕ)) heq)
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨⟨p.2.1, hp.2⟩, Finset.mem_univ _, ?_⟩
        exact Prod.ext hp.1.symm (Fin.ext rfl)
    simpa using hbij
  have hsum_le :
      ∑ p ∈ S, ∫ x, ‖h p x‖ ^ 2 ∂P.dist p.1 ≤
        (b : ℝ) * (2 * β ^ 2 * P.σ ^ 2 + 2 * P.L ^ 2 * ‖xNext - st.iter i‖ ^ 2) := by
    calc
      ∑ p ∈ S, ∫ x, ‖h p x‖ ^ 2 ∂P.dist p.1
          ≤ ∑ _p ∈ S, (2 * β ^ 2 * P.σ ^ 2 + 2 * P.L ^ 2 * ‖xNext - st.iter i‖ ^ 2) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rw [hp.1]
            exact integral_norm_sampleInnov_sq_le P hβ0 hβ1 i xNext (st.iter i)
      _ = (b : ℝ) * (2 * β ^ 2 * P.σ ^ 2 + 2 * P.L ^ 2 * ‖xNext - st.iter i‖ ^ 2) := by
            rw [Finset.sum_const, hcardS, nsmul_eq_mul]
  calc
    ((b : ℝ)⁻¹) ^ 2 * ∑ p ∈ S, ∫ x, ‖h p x‖ ^ 2 ∂P.dist p.1
        ≤ ((b : ℝ)⁻¹) ^ 2 *
            ((b : ℝ) * (2 * β ^ 2 * P.σ ^ 2 + 2 * P.L ^ 2 * ‖xNext - st.iter i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = 2 * β ^ 2 * P.σ ^ 2 / (b : ℝ) + 2 * P.L ^ 2 / (b : ℝ) * ‖xNext - st.iter i‖ ^ 2 := by
          field_simp [hbpos.ne']

/-- Initial gradient estimation error bound (`t = 0`, batch size `B = b * E`):
`𝔼‖e_0‖^2 ≤ σ^2 / (b E N)`. -/
theorem fedMVR_init_gradError_sq_le (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    (η β : ℕ → ℝ) (x₀ : V) :
    ∫ ξ, ‖gradError P.grad (fedMVR (T := T) hE P.stochGrad η β x₀ ξ 0)‖ ^ 2
        ∂sampleMeasure (T := T) (B := b * E) P.dist ≤
      P.σ ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ)) := by
  have _ := P.isProb
  have _ := isProbabilityMeasure_stepMeasure (B := b * E) (D := P.dist)
  have hB0 : 0 < b * E := Nat.mul_pos hb hE
  have hBpos : (0 : ℝ) < (b * E : ℕ) := Nat.cast_pos.mpr hB0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr P.hN
  have hmeas_init : Measurable fun z : StepDraw N (b * E) Ξ ↦
      ‖gradError P.grad (fedMVRInit P.stochGrad x₀ z)‖ ^ 2 := by
    simp_rw [gradError_eq, avgMom_fedMVRInit P.hN, avgTrueGrad_eq, iter_fedMVRInit, clientAvg_eq]
    refine ((((Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_batchGrad le_rfl P.meas_stochGrad j measurable_const measurable_id).const_smul
        _).sub measurable_const).norm).pow_const 2
  have hpull :
      ∫ ξ, ‖gradError P.grad (fedMVR (T := T) hE P.stochGrad η β x₀ ξ 0)‖ ^ 2
          ∂sampleMeasure (T := T) (B := b * E) P.dist =
        ∫ z, ‖gradError P.grad (fedMVRInit P.stochGrad x₀ z)‖ ^ 2
          ∂stepMeasure (B := b * E) P.dist := by
    simp only [fedMVR_zero]
    rw [sampleMeasure_eq]
    exact integral_eval_pi (fun _ : Fin (T + 1) ↦ stepMeasure (B := b * E) P.dist) 0
      hmeas_init.aestronglyMeasurable
  rw [hpull]
  let h : (Fin N × Fin (b * E)) → Ξ → V := fun p x ↦ P.stochGrad p.1 x₀ x - P.grad p.1 x₀
  have hEq : ∀ z : StepDraw N (b * E) Ξ,
      gradError P.grad (fedMVRInit P.stochGrad x₀ z) =
        (((N : ℝ) * ((b * E : ℕ) : ℝ))⁻¹) • ∑ p : Fin N × Fin (b * E), h p (z p) := by
    intro z
    rw [gradError_eq, avgMom_fedMVRInit P.hN, avgTrueGrad_eq]
    simp_rw [iter_fedMVRInit]
    rw [← clientAvg_sub, clientAvg_eq]
    have hinner : ∀ i : Fin N,
        batchGrad P.stochGrad i (b * E) le_rfl x₀ z - P.grad i x₀ =
          (((b * E : ℕ) : ℝ)⁻¹) • ∑ r : Fin (b * E), h (i, r) (z (i, r)) := by
      intro i
      rw [batchGrad_eq]
      unfold h
      have hconst : (((b * E : ℕ) : ℝ)⁻¹) • ∑ _r : Fin (b * E), P.grad i x₀ = P.grad i x₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ (b * E), smul_smul, inv_mul_cancel₀ hBpos.ne', one_smul]
      conv_lhs => rhs; rw [← hconst]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      rfl
    simp_rw [hinner]
    rw [← Finset.smul_sum, smul_smul, ← mul_inv]
    congr 1
    exact (Fintype.sum_prod_type fun p : Fin N × Fin (b * E) ↦ h p (z p)).symm
  have hmeas_h : ∀ p, Measurable (h p) := fun p ↦
    ((P.meas_stochGrad p.1).comp (measurable_const.prodMk measurable_id)).sub measurable_const
  have hbdd_h : ∀ p, ∃ C : ℝ, ∀ x, ‖h p x‖ ≤ C := fun p ↦
    ⟨P.G + ‖P.grad p.1 x₀‖, fun x ↦
      (norm_sub_le _ _).trans (add_le_add (P.boundedGrad p.1 x₀ x) le_rfl)⟩
  have hzero_h : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin (b * E))),
      ∫ x, h p x ∂P.dist p.1 = 0 := fun p _ ↦ by
    have _ := P.isProb p.1
    have hint_s : Integrable (fun x ↦ P.stochGrad p.1 x₀ x) (P.dist p.1) :=
      integrable_of_measurable_bounded
        ((P.meas_stochGrad p.1).comp (measurable_const.prodMk measurable_id))
        (P.boundedGrad p.1 x₀)
    unfold h
    rw [integral_sub hint_s (integrable_const _),
      P.unbiased p.1 x₀, integral_const, probReal_univ, one_smul, sub_self]
  have hpi := integral_norm_sum_sq_pi (fun p : Fin N × Fin (b * E) ↦ P.dist p.1)
    Finset.univ h hmeas_h hbdd_h hzero_h
  have hnorm_eq : ∀ z, ‖gradError P.grad (fedMVRInit P.stochGrad x₀ z)‖ ^ 2 =
      (((N : ℝ) * ((b * E : ℕ) : ℝ))⁻¹) ^ 2 * ‖∑ p : Fin N × Fin (b * E), h p (z p)‖ ^ 2 := by
    intro z
    rw [hEq z, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  simp_rw [hnorm_eq]
  rw [integral_const_mul, stepMeasure_eq, hpi]
  have hsum_le :
      ∑ p : Fin N × Fin (b * E), ∫ x, ‖h p x‖ ^ 2 ∂P.dist p.1 ≤
        ((N : ℝ) * ((b * E : ℕ) : ℝ)) * P.σ ^ 2 := by
    calc
      ∑ p : Fin N × Fin (b * E), ∫ x, ‖h p x‖ ^ 2 ∂P.dist p.1
          ≤ ∑ _p : Fin N × Fin (b * E), P.σ ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ P.boundedVar p.1 x₀
      _ = ((N : ℝ) * ((b * E : ℕ) : ℝ)) * P.σ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  calc
    (((N : ℝ) * ((b * E : ℕ) : ℝ))⁻¹) ^ 2 *
        ∑ p : Fin N × Fin (b * E), ∫ x, ‖h p x‖ ^ 2 ∂P.dist p.1
        ≤ (((N : ℝ) * ((b * E : ℕ) : ℝ))⁻¹) ^ 2 * (((N : ℝ) * ((b * E : ℕ) : ℝ)) * P.σ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = P.σ ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ)) := by
          push_cast
          have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
          have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
          field_simp [hNpos.ne', hbpos.ne', hEpos.ne']

/-! ### Factored integrability helpers along `fedMVR` -/

/-- Measurability and uniform norm bound for `gradError P.grad (fedMVR ... s)`. -/
theorem measurable_and_bdd_gradError (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) (s : ℕ) :
    Measurable (fun ξ : SampleSpace T N (b * E) Ξ ↦
        gradError P.grad (fedMVR hE P.stochGrad η β x₀ ξ s)) ∧
    ∃ C : ℝ, ∀ ξ : SampleSpace T N (b * E) Ξ,
      ‖gradError P.grad (fedMVR hE P.stochGrad η β x₀ ξ s)‖ ≤ C := by
  have hm := measurable_fedMVR (T := T) (b := b) hE P.meas_stochGrad η β x₀ s
  have hgrad_cont : ∀ i, Continuous (P.grad i) := fun i ↦
    continuous_grad_of_isLSmooth (P.smooth i)
  refine ⟨?_, ?_⟩
  · simp_rw [gradError_eq, avgMom_eq, avgTrueGrad_eq, clientAvg_eq]
    exact ((Finset.measurable_sum Finset.univ fun i _ ↦ hm.2 i).const_smul _).sub
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        (hgrad_cont i).measurable.comp (hm.1 i)).const_smul _)
  · set R := ‖x₀‖ + ∑ u ∈ Finset.range s, η u * ((2 * u + 1 : ℕ) : ℝ) * P.G
    set Mgrad := ∑ i : Fin N, (‖P.grad i 0‖ + P.L * R)
    refine ⟨((2 * s + 1 : ℕ) : ℝ) * P.G + Mgrad, fun ξ ↦ ?_⟩
    rw [gradError_eq, avgMom_eq, avgTrueGrad_eq]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact norm_clientAvg_le P.hN fun i ↦
        norm_fedMVR_mom_le P.hN hb hE P.boundedGrad η hβ0 hβ1 x₀ ξ s i
    · refine norm_clientAvg_le P.hN fun i ↦ ?_
      have hxi := norm_fedMVR_iter_le P.hN hb hE P.boundedGrad hη0 hβ0 hβ1 x₀ ξ s i
      have hlip := (P.smooth i).grad_lip ((fedMVR hE P.stochGrad η β x₀ ξ s).iter i) 0
      simp only [sub_zero] at hlip
      have hgi : ‖P.grad i ((fedMVR hE P.stochGrad η β x₀ ξ s).iter i)‖ ≤
          ‖P.grad i 0‖ + P.L * R := by
        have := norm_sub_norm_le (P.grad i ((fedMVR hE P.stochGrad η β x₀ ξ s).iter i))
          (P.grad i 0)
        nlinarith [P.hL.le]
      have hR0 : 0 ≤ R := by
        dsimp only [R]
        refine add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun u _ ↦ ?_)
        have := hη0 u; have := P.hG; positivity
      exact hgi.trans (Finset.single_le_sum (f := fun j : Fin N ↦ ‖P.grad j 0‖ + P.L * R)
        (fun j _ ↦ add_nonneg (norm_nonneg _) (mul_nonneg P.hL.le hR0)) (Finset.mem_univ i))

/-- Factored measurability and uniform norm bound for `globalInnovation` along `fedMVR`. -/
theorem measurable_and_bdd_globalInnovation (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) {t : ℕ} (ht : t < T) :
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    Measurable (fun ξ ↦
        globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
          (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)) ∧
    ∃ C : ℝ, ∀ ξ,
      ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
        (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)‖ ≤ C := by
  intro st
  have hZ_eq : ∀ ξ,
      globalInnovation (b := b) hE P (η t) (β t) t (st t ξ) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩) =
        gradError P.grad (st (t + 1) ξ) - (1 - β t) • gradError P.grad (st t ξ) := fun ξ ↦ by
    have hs := fedMVR_succ hE P.stochGrad η β x₀ ξ ht
    dsimp only [st]
    rw [hs, gradError_fedMVRStep]; abel
  have h0 := measurable_and_bdd_gradError (T := T) hE hb P hη0 hβ0 hβ1 x₀ t
  have h1 := measurable_and_bdd_gradError (T := T) hE hb P hη0 hβ0 hβ1 x₀ (t + 1)
  refine ⟨?_, ?_⟩
  · simp_rw [hZ_eq]
    exact h1.1.sub (h0.1.const_smul (1 - β t))
  · rcases h0.2 with ⟨C0, hC0⟩
    rcases h1.2 with ⟨C1, hC1⟩
    refine ⟨C1 + |1 - β t| * C0, fun ξ ↦ ?_⟩
    rw [hZ_eq ξ]
    refine (norm_sub_le _ _).trans (add_le_add (hC1 ξ) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC0 ξ) (abs_nonneg _)

/-- Integrability of `‖avgMom (st t ξ)‖^2`, `iterConsensusErr (st t ξ)`, and
`momConsensusErr (st t ξ)` under `sampleMeasure`. -/
theorem integrable_fedMVR_stats (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) (t : ℕ) :
    let st := fun ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ t
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    Integrable (fun ξ ↦ ‖avgMom (st ξ)‖ ^ 2) μ ∧
    Integrable (fun ξ ↦ iterConsensusErr (st ξ)) μ ∧
    Integrable (fun ξ ↦ momConsensusErr (st ξ)) μ ∧
    Integrable (fun ξ ↦ ‖gradError P.grad (st ξ)‖ ^ 2) μ := by
  intro st μ
  have _ := P.isProb
  have _ := isProbabilityMeasure_sampleMeasure (T := T) (B := b * E) (D := P.dist)
  have hmeas := measurable_fedMVR (T := T) (b := b) hE P.meas_stochGrad η β x₀ t
  have herr := measurable_and_bdd_gradError (T := T) hE hb P hη0 hβ0 hβ1 x₀ t
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine integrable_of_measurable_bounded
      ((((Finset.measurable_sum Finset.univ fun i _ ↦ hmeas.2 i).const_smul _).norm).pow_const 2)
      (C := (((2 * t + 1 : ℕ) : ℝ) * P.G) ^ 2) fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_clientAvg_le P.hN fun i ↦
        norm_fedMVR_mom_le P.hN hb hE P.boundedGrad η hβ0 hβ1 x₀ ξ t i) 2
  · simp_rw [iterConsensusErr_eq]
    refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
    set R := ‖x₀‖ + ∑ u ∈ Finset.range t, η u * ((2 * u + 1 : ℕ) : ℝ) * P.G
    refine integrable_of_measurable_bounded
      (by
        simp_rw [avgIter_eq, clientAvg_eq]
        exact (((hmeas.1 i).sub ((Finset.measurable_sum Finset.univ fun j _ ↦
          hmeas.1 j).const_smul _)).norm).pow_const 2)
      (C := (2 * R) ^ 2) fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 := norm_fedMVR_iter_le P.hN hb hE P.boundedGrad hη0 hβ0 hβ1 x₀ ξ t i
    have h2 := norm_clientAvg_le P.hN fun j ↦
      norm_fedMVR_iter_le P.hN hb hE P.boundedGrad hη0 hβ0 hβ1 x₀ ξ t j
    have := norm_sub_le ((st ξ).iter i) (avgIter (st ξ))
    dsimp only [st, R] at this ⊢
    rw [avgIter_eq] at this ⊢
    linarith
  · simp_rw [momConsensusErr_eq]
    refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
    refine integrable_of_measurable_bounded
      (by
        simp_rw [avgMom_eq, clientAvg_eq]
        exact (((hmeas.2 i).sub ((Finset.measurable_sum Finset.univ fun j _ ↦
          hmeas.2 j).const_smul _)).norm).pow_const 2)
      (C := (2 * (((2 * t + 1 : ℕ) : ℝ) * P.G)) ^ 2) fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 := norm_fedMVR_mom_le P.hN hb hE P.boundedGrad η hβ0 hβ1 x₀ ξ t i
    have h2 := norm_clientAvg_le P.hN fun j ↦
      norm_fedMVR_mom_le P.hN hb hE P.boundedGrad η hβ0 hβ1 x₀ ξ t j
    have := norm_sub_le ((st ξ).mom i) (avgMom (st ξ))
    dsimp only [st] at this ⊢
    rw [avgMom_eq] at this ⊢
    linarith
  · rcases herr.2 with ⟨C, hC⟩
    refine integrable_of_measurable_bounded ((herr.1.norm).pow_const 2)
      (C := (max C 0) ^ 2) fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hC ξ).trans (le_max_left _ _)) 2

/-- Integrability of the squared norm of `globalInnovation` along `fedMVR`. -/
private lemma integrable_norm_sq_globalInnovation (hE : 0 < E) (hb : 0 < b)
    (P : FedProblem N V Ξ) {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s)
    (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1) (x₀ : V) {t : ℕ} (ht : t < T) :
    Integrable (fun ξ : SampleSpace T N (b * E) Ξ ↦
        ‖globalInnovation (b := b) hE P (η t) (β t) t
          (fedMVR (T := T) hE P.stochGrad η β x₀ ξ t) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)‖ ^ 2)
      (sampleMeasure (T := T) (B := b * E) P.dist) := by
  have _ := P.isProb
  have _ := isProbabilityMeasure_sampleMeasure (T := T) (B := b * E) (D := P.dist)
  have hZ := measurable_and_bdd_globalInnovation (T := T) hE hb P hη0 hβ0 hβ1 x₀ ht
  rcases hZ.2 with ⟨CZ, hCZ⟩
  refine integrable_of_measurable_bounded ((hZ.1.norm).pow_const 2)
    (C := (max CZ 0) ^ 2) fun ξ ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hCZ ξ).trans (le_max_left _ _)) 2

/-- **Trajectory Lemma 1 (Orthogonality & Error Recursion for `fedMVR`)**:
At every iteration `t < T`, the expected inner product between `(1 - β_t) e_t` and the fresh
innovation `Z_{t+1}` vanishes, yielding
`𝔼‖e_{t+1}‖^2 = (1 - β_t)^2 𝔼‖e_t‖^2 + 𝔼‖Z_{t+1}‖^2`. -/
theorem fedMVR_gradError_sq_succ (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) {t : ℕ} (ht : t < T) :
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    (∫ ξ, ⟪(1 - β t) • gradError P.grad (st t ξ),
        globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
          (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)⟫ ∂μ = 0) ∧
    (∫ ξ, ‖gradError P.grad (st (t + 1) ξ)‖ ^ 2 ∂μ =
      (1 - β t) ^ 2 * ∫ ξ, ‖gradError P.grad (st t ξ)‖ ^ 2 ∂μ +
        ∫ ξ, ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
          (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)‖ ^ 2 ∂μ) := by
  intro st μ
  have _ := P.isProb
  have _ := isProbabilityMeasure_stepMeasure (B := b * E) (D := P.dist)
  have _ := isProbabilityMeasure_sampleMeasure (T := T) (B := b * E) (D := P.dist)
  have herr := measurable_and_bdd_gradError (T := T) hE hb P hη0 hβ0 hβ1 x₀ t
  have hZ := measurable_and_bdd_globalInnovation (T := T) hE hb P hη0 hβ0 hβ1 x₀ ht
  have hcross_int : Integrable (fun ξ ↦
      ⟪(1 - β t) • gradError P.grad (st t ξ),
        globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
          (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)⟫) μ := by
    rcases herr.2 with ⟨C0, hC0⟩
    rcases hZ.2 with ⟨CZ, hCZ⟩
    have hm : Measurable (fun ξ ↦
        ⟪(1 - β t) • gradError P.grad (st t ξ),
          globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
            (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)⟫) :=
      continuous_inner.measurable.comp ((herr.1.const_smul (1 - β t)).prodMk hZ.1)
    refine integrable_of_measurable_bounded hm
      (C := (|1 - β t| * max C0 0) * max CZ 0) fun ξ ↦ ?_
    rw [Real.norm_eq_abs]
    calc
      |⟪(1 - β t) • gradError P.grad (st t ξ),
          globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
            (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)⟫|
          ≤ ‖(1 - β t) • gradError P.grad (st t ξ)‖ *
              ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
                (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)‖ := abs_real_inner_le_norm _ _
      _ ≤ (|1 - β t| * max C0 0) * max CZ 0 := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left ((hC0 ξ).trans (le_max_left _ _)) (abs_nonneg _))
              ((hCZ ξ).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  have hortho :
      ∫ ξ, ⟪(1 - β t) • gradError P.grad (st t ξ),
        globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
          (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)⟫ ∂μ = 0 := by
    let Φ : SampleSpace T N (b * E) Ξ → StepDraw N (b * E) Ξ → ℝ := fun ξ z ↦
      ⟪(1 - β t) • gradError P.grad (st t ξ),
        globalInnovation (b := b) hE P (η t) (β t) t (st t ξ) z⟫
    have hΦ : ∀ ξ z, Φ (Function.update ξ ⟨t + 1, Nat.succ_lt_succ ht⟩ z) = Φ ξ := by
      intro ξ z; ext w
      simp only [Φ, st, fedMVR_update_succ hE P.stochGrad η β x₀ ξ ht z]
    have hfub := integral_apply_eval_eq_integral_integral
      (μ := fun _ : Fin (T + 1) ↦ stepMeasure (B := b * E) P.dist)
      (i := ⟨t + 1, Nat.succ_lt_succ ht⟩) (Φ := Φ) hΦ hcross_int
    have hμ_eq : μ = Measure.pi (fun _ : Fin (T + 1) ↦ stepMeasure (B := b * E) P.dist) :=
      sampleMeasure_eq P.dist
    rw [hμ_eq]
    change ∫ ξ, Φ ξ (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)
      ∂Measure.pi (fun _ : Fin (T + 1) ↦ stepMeasure (B := b * E) P.dist) = 0
    rw [hfub]
    have hinner0 : ∀ ξ, ∫ z, Φ ξ z ∂stepMeasure (B := b * E) P.dist = 0 := by
      intro ξ
      have hZ_int_z : Integrable (fun z ↦
          globalInnovation (b := b) hE P (η t) (β t) t (st t ξ) z)
          (stepMeasure (B := b * E) P.dist) := by
        unfold globalInnovation
        simp_rw [clientAvg_eq]
        exact (integrable_finsetSum Finset.univ fun i _ ↦
          integrable_clientInnovation_draw hE hb P (η t) (β t) t (st t ξ) (ξ 0) i).smul _
      have hclm := ContinuousLinearMap.integral_comp_comm
        (innerSL ℝ ((1 - β t) • gradError P.grad (st t ξ))) hZ_int_z
      simp only [innerSL_apply_apply,
        integral_globalInnovation_eq_zero hE hb P (η t) (β t) t (st t ξ) (ξ 0),
        inner_zero_right] at hclm
      exact hclm
    simp [hinner0]
  refine ⟨hortho, ?_⟩
  have hsq_err_int : Integrable (fun ξ ↦ ‖gradError P.grad (st t ξ)‖ ^ 2) μ :=
    (integrable_fedMVR_stats (T := T) hE hb P hη0 hβ0 hβ1 x₀ t).2.2.2
  have hsq_Z_int : Integrable (fun ξ ↦
      ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
        (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)‖ ^ 2) μ :=
    integrable_norm_sq_globalInnovation hE hb P hη0 hβ0 hβ1 x₀ ht
  have hexp : ∀ ξ,
      ‖gradError P.grad (st (t + 1) ξ)‖ ^ 2 =
        ((1 - β t) ^ 2 * ‖gradError P.grad (st t ξ)‖ ^ 2 +
          2 * ⟪(1 - β t) • gradError P.grad (st t ξ),
            globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
              (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)⟫) +
          ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
            (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)‖ ^ 2 := fun ξ ↦ by
    have hs : st (t + 1) ξ = fedMVRStep hE P.stochGrad (η t) (β t) t (st t ξ)
        (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩) := fedMVR_succ hE P.stochGrad η β x₀ ξ ht
    rw [hs, gradError_fedMVRStep hE P (η t) (β t) t (st t ξ), norm_add_sq_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h12_int : Integrable (fun ξ ↦
      (1 - β t) ^ 2 * ‖gradError P.grad (st t ξ)‖ ^ 2 +
        2 * ⟪(1 - β t) • gradError P.grad (st t ξ),
          globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
            (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)⟫) μ :=
    (hsq_err_int.const_mul _).add (hcross_int.const_mul 2)
  simp_rw [hexp]
  rw [integral_add h12_int hsq_Z_int,
    integral_add (hsq_err_int.const_mul _) (hcross_int.const_mul 2),
    integral_const_mul, integral_const_mul, hortho, mul_zero, add_zero]

/-- Fubini bridge for integrating a fresh-draw function `F (st t ξ) (ξ ⟨t+1⟩)` over
`sampleMeasure`. -/
private theorem integral_fresh_draw_eq (hE : 0 < E) (P : FedProblem N V Ξ)
    (η β : ℕ → ℝ) (x₀ : V) {t : ℕ} (ht : t < T)
    (F : FedMVRState N V → StepDraw N (b * E) Ξ → ℝ)
    (hint : Integrable (fun ξ : SampleSpace T N (b * E) Ξ ↦
        F (fedMVR hE P.stochGrad η β x₀ ξ t) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩))
      (sampleMeasure (T := T) (B := b * E) P.dist)) :
    (∫ ξ, F (fedMVR hE P.stochGrad η β x₀ ξ t) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)
        ∂sampleMeasure (T := T) (B := b * E) P.dist =
      ∫ ξ, ∫ z, F (fedMVR hE P.stochGrad η β x₀ ξ t) z ∂stepMeasure (B := b * E) P.dist
        ∂sampleMeasure (T := T) (B := b * E) P.dist) ∧
    Integrable (fun ξ ↦ ∫ z, F (fedMVR hE P.stochGrad η β x₀ ξ t) z
        ∂stepMeasure (B := b * E) P.dist)
      (sampleMeasure (T := T) (B := b * E) P.dist) := by
  have _ := P.isProb
  have _ := isProbabilityMeasure_stepMeasure (B := b * E) (D := P.dist)
  let Φ : SampleSpace T N (b * E) Ξ → StepDraw N (b * E) Ξ → ℝ :=
    fun ξ z ↦ F (fedMVR hE P.stochGrad η β x₀ ξ t) z
  have hΦ : ∀ ξ z, Φ (Function.update ξ ⟨t + 1, Nat.succ_lt_succ ht⟩ z) = Φ ξ := by
    intro ξ z; ext w
    simp only [Φ, fedMVR_update_succ hE P.stochGrad η β x₀ ξ ht z]
  rw [sampleMeasure_eq] at hint ⊢
  refine ⟨integral_apply_eval_eq_integral_integral
    (μ := fun _ : Fin (T + 1) ↦ stepMeasure (B := b * E) P.dist)
    (i := ⟨t + 1, Nat.succ_lt_succ ht⟩) (Φ := Φ) hΦ hint, ?_⟩
  have hmp := measurePreserving_update (fun _ : Fin (T + 1) ↦ stepMeasure (B := b * E) P.dist)
    ⟨t + 1, Nat.succ_lt_succ ht⟩
  have hcomp := hmp.integrable_comp_of_integrable hint
  have hEq : ((fun ξ : SampleSpace T N (b * E) Ξ ↦
      F (fedMVR hE P.stochGrad η β x₀ ξ t) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)) ∘
      fun p : SampleSpace T N (b * E) Ξ × StepDraw N (b * E) Ξ ↦
        Function.update p.1 ⟨t + 1, Nat.succ_lt_succ ht⟩ p.2) = fun p ↦ Φ p.1 p.2 := by
    ext ⟨ξ, z⟩
    simp only [Function.comp_apply, Φ, fedMVR_update_succ hE P.stochGrad η β x₀ ξ ht z,
      Function.update_self]
  rw [hEq] at hcomp
  exact hcomp.integral_prod_left

/-- Expected global innovation variance bound on local steps (`(t + 1) % E ≠ 0`). -/
theorem fedMVR_innovation_sq_le_local (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) {t : ℕ} (ht : t < T) (hloc : (t + 1) % E ≠ 0) :
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    ∫ ξ, ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
        (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)‖ ^ 2 ∂μ ≤
      2 * (β t) ^ 2 * P.σ ^ 2 / ((b : ℝ) * (N : ℝ)) +
        2 * P.L ^ 2 / ((b : ℝ) * (N : ℝ)) *
          ((η t) ^ 2 * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
            (η t) ^ 2 * ∫ ξ, momConsensusErr (st t ξ) ∂μ) := by
  intro st μ
  have _ := P.isProb
  have _ := isProbabilityMeasure_sampleMeasure (T := T) (B := b * E) (D := P.dist)
  have hsq_Z_int : Integrable (fun ξ ↦
      ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
        (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)‖ ^ 2) μ :=
    integrable_norm_sq_globalInnovation hE hb P hη0 hβ0 hβ1 x₀ ht
  have hfub := integral_fresh_draw_eq hE P η β x₀ ht
    (fun s z ↦ ‖globalInnovation (b := b) hE P (η t) (β t) t s z‖ ^ 2) hsq_Z_int
  have hstats := integrable_fedMVR_stats (T := T) hE hb P hη0 hβ0 hβ1 x₀ t
  have hstat1 : Integrable (fun ξ ↦ ‖avgMom (st t ξ)‖ ^ 2) μ := hstats.1
  have hstat3 : Integrable (fun ξ ↦ momConsensusErr (st t ξ)) μ := hstats.2.2.1
  have hpw : ∀ ξ,
      ∫ z, ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ) z‖ ^ 2
          ∂stepMeasure (B := b * E) P.dist ≤
        2 * (β t) ^ 2 * P.σ ^ 2 / ((b : ℝ) * (N : ℝ)) +
          2 * P.L ^ 2 / ((b : ℝ) * (N : ℝ)) *
            ((η t) ^ 2 * ‖avgMom (st t ξ)‖ ^ 2 + (η t) ^ 2 * momConsensusErr (st t ξ)) := by
    intro ξ
    have hinner := integral_norm_globalInnovation_sq_le hE hb P (η := η t) (hβ0 t) (hβ1 t) t
      (st t ξ) (ξ 0)
    simp only [hloc, ↓reduceIte] at hinner
    rw [displacement_sq_fedMVRStep_local P.hN hE P.stochGrad (η t) (β t) hloc (st t ξ) (ξ 0)]
      at hinner
    exact hinner
  have hrhs_int : Integrable (fun ξ ↦
      2 * P.L ^ 2 / ((b : ℝ) * (N : ℝ)) *
        ((η t) ^ 2 * ‖avgMom (st t ξ)‖ ^ 2 + (η t) ^ 2 * momConsensusErr (st t ξ))) μ :=
    ((hstat1.const_mul _).add (hstat3.const_mul _)).const_mul _
  rw [hfub.1]
  calc
    ∫ ξ, ∫ z, ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ) z‖ ^ 2
          ∂stepMeasure (B := b * E) P.dist ∂μ
        ≤ ∫ ξ, (2 * (β t) ^ 2 * P.σ ^ 2 / ((b : ℝ) * (N : ℝ)) +
            2 * P.L ^ 2 / ((b : ℝ) * (N : ℝ)) *
              ((η t) ^ 2 * ‖avgMom (st t ξ)‖ ^ 2 + (η t) ^ 2 * momConsensusErr (st t ξ))) ∂μ :=
          integral_mono hfub.2 ((integrable_const _).add hrhs_int) hpw
    _ = 2 * (β t) ^ 2 * P.σ ^ 2 / ((b : ℝ) * (N : ℝ)) +
          2 * P.L ^ 2 / ((b : ℝ) * (N : ℝ)) *
            ((η t) ^ 2 * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
              (η t) ^ 2 * ∫ ξ, momConsensusErr (st t ξ) ∂μ) := by
          rw [integral_add (integrable_const _) hrhs_int,
            integral_const, probReal_univ, one_smul, integral_const_mul,
            integral_add (hstat1.const_mul _) (hstat3.const_mul _),
            integral_const_mul, integral_const_mul]

/-- Expected global innovation variance bound on synchronization steps (`(t + 1) % E = 0`). -/
theorem fedMVR_innovation_sq_le_sync (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) {t : ℕ} (ht : t < T) (hsync : (t + 1) % E = 0) :
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    ∫ ξ, ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
        (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)‖ ^ 2 ∂μ ≤
      2 * (β t) ^ 2 * P.σ ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ)) +
        2 * P.L ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ)) *
          (∫ ξ, iterConsensusErr (st t ξ) ∂μ +
            (η t) ^ 2 * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ) := by
  intro st μ
  have _ := P.isProb
  have _ := isProbabilityMeasure_sampleMeasure (T := T) (B := b * E) (D := P.dist)
  have hsq_Z_int : Integrable (fun ξ ↦
      ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
        (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)‖ ^ 2) μ :=
    integrable_norm_sq_globalInnovation hE hb P hη0 hβ0 hβ1 x₀ ht
  have hfub := integral_fresh_draw_eq hE P η β x₀ ht
    (fun s z ↦ ‖globalInnovation (b := b) hE P (η t) (β t) t s z‖ ^ 2) hsq_Z_int
  have hstats := integrable_fedMVR_stats (T := T) hE hb P hη0 hβ0 hβ1 x₀ t
  have hstat1 : Integrable (fun ξ ↦ ‖avgMom (st t ξ)‖ ^ 2) μ := hstats.1
  have hstat2 : Integrable (fun ξ ↦ iterConsensusErr (st t ξ)) μ := hstats.2.1
  have hpw : ∀ ξ,
      ∫ z, ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ) z‖ ^ 2
          ∂stepMeasure (B := b * E) P.dist ≤
        2 * (β t) ^ 2 * P.σ ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ)) +
          2 * P.L ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ)) *
            (iterConsensusErr (st t ξ) + (η t) ^ 2 * ‖avgMom (st t ξ)‖ ^ 2) := by
    intro ξ
    have hinner := integral_norm_globalInnovation_sq_le hE hb P (η := η t) (hβ0 t) (hβ1 t) t
      (st t ξ) (ξ 0)
    simp only [hsync, ↓reduceIte, Nat.cast_mul] at hinner
    rw [displacement_sq_fedMVRStep_sync P.hN hE P.stochGrad (η t) (β t) hsync (st t ξ) (ξ 0)]
      at hinner
    exact hinner
  have hrhs_int : Integrable (fun ξ ↦
      2 * P.L ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ)) *
        (iterConsensusErr (st t ξ) + (η t) ^ 2 * ‖avgMom (st t ξ)‖ ^ 2)) μ :=
    (hstat2.add (hstat1.const_mul _)).const_mul _
  rw [hfub.1]
  calc
    ∫ ξ, ∫ z, ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ) z‖ ^ 2
          ∂stepMeasure (B := b * E) P.dist ∂μ
        ≤ ∫ ξ, (2 * (β t) ^ 2 * P.σ ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ)) +
            2 * P.L ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ)) *
              (iterConsensusErr (st t ξ) + (η t) ^ 2 * ‖avgMom (st t ξ)‖ ^ 2)) ∂μ :=
          integral_mono hfub.2 ((integrable_const _).add hrhs_int) hpw
    _ = 2 * (β t) ^ 2 * P.σ ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ)) +
          2 * P.L ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ)) *
            (∫ ξ, iterConsensusErr (st t ξ) ∂μ +
              (η t) ^ 2 * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ) := by
          rw [integral_add (integrable_const _) hrhs_int,
            integral_const, probReal_univ, one_smul, integral_const_mul,
            integral_add hstat2 (hstat1.const_mul _), integral_const_mul]

/-- On a local step `(t + 1) % E ≠ 0`, each client's local error `e_t^{(i)} = d_t^{(i)} -`
`∇ F_i(ω_t^{(i)})` satisfies `e_{t+1}^{(i)} = (1 - β_t) e_t^{(i)} + ν_t^{(i)}`. -/
theorem clientInnovation_eq_local (hE : 0 < E) (P : FedProblem N V Ξ)
    (η β : ℕ → ℝ) (x₀ : V) {t : ℕ} (ht : t < T) (hloc : (t + 1) % E ≠ 0)
    (ξ : SampleSpace T N (b * E) Ξ) (i : Fin N) :
    let st := fun s ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    clientInnovation (b := b) hE P (η t) (β t) t (st t) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩) i =
      ((st (t + 1)).mom i - P.grad i ((st (t + 1)).iter i)) -
        (1 - β t) • ((st t).mom i - P.grad i ((st t).iter i)) := by
  intro st
  have hs : st (t + 1) = fedMVRStep hE P.stochGrad (η t) (β t) t (st t)
      (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩) := fedMVR_succ hE P.stochGrad η β x₀ ξ ht
  have hiter : (fedMVRStep hE P.stochGrad (η t) (β t) t (st t)
      (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)).iter i = (st (t + 1)).iter i := by rw [← hs]
  have hmom : (st (t + 1)).mom i =
      stormDirection (β t) ((st t).mom i)
        (batchGrad P.stochGrad i b (Nat.le_mul_of_pos_right b hE)
          ((st (t + 1)).iter i) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩))
        (batchGrad P.stochGrad i b (Nat.le_mul_of_pos_right b hE)
          ((st t).iter i) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)) := by
    rw [hs, mom_fedMVRStep_local hE P.stochGrad (η t) (β t) hloc,
      ← iter_fedMVRStep_local hE P.stochGrad (η t) (β t) hloc (st t)
        (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩) i]
  unfold clientInnovation
  simp only [hloc, ↓reduceIte, hiter, hmom, stormDirection_eq, smul_sub]
  abel

/-- Client-averaged expected squared-norm bound for `clientInnovation` on local steps
(`(t + 1) % E ≠ 0`):
`(1 / N) ∑_i 𝔼‖ν_t^{(i)}‖^2 ≤ 2 β_t^2 σ^2 / b + (2 L^2 / b) (η_t^2 𝔼‖d̄_t‖^2 + η_t^2 𝔼 Δ_t^d)`. -/
theorem fedMVR_client_innovation_sq_le_local (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) {t : ℕ} (ht : t < T) (hloc : (t + 1) % E ≠ 0) :
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    ((N : ℝ)⁻¹) * ∑ i : Fin N,
        ∫ ξ, ‖clientInnovation (b := b) hE P (η t) (β t) t (st t ξ)
          (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩) i‖ ^ 2 ∂μ ≤
      2 * (β t) ^ 2 * P.σ ^ 2 / (b : ℝ) +
        2 * P.L ^ 2 / (b : ℝ) *
          ((η t) ^ 2 * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
            (η t) ^ 2 * ∫ ξ, momConsensusErr (st t ξ) ∂μ) := by
  intro st μ
  have _ := P.isProb
  have _ := isProbabilityMeasure_sampleMeasure (T := T) (B := b * E) (D := P.dist)
  have hmeas_t := measurable_fedMVR (T := T) (b := b) hE P.meas_stochGrad η β x₀ t
  have hmeas_t1 := measurable_fedMVR (T := T) (b := b) hE P.meas_stochGrad η β x₀ (t + 1)
  have hgrad_cont : ∀ i, Continuous (P.grad i) := fun i ↦
    continuous_grad_of_isLSmooth (P.smooth i)
  have hci_eq : ∀ (i : Fin N) (ξ : SampleSpace T N (b * E) Ξ),
      clientInnovation (b := b) hE P (η t) (β t) t (st t ξ) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩) i =
        ((st (t + 1) ξ).mom i - P.grad i ((st (t + 1) ξ).iter i)) -
          (1 - β t) • ((st t ξ).mom i - P.grad i ((st t ξ).iter i)) := fun i ξ ↦
    clientInnovation_eq_local hE P η β x₀ ht hloc ξ i
  have hint_ci : ∀ i : Fin N, Integrable (fun ξ ↦
      ‖clientInnovation (b := b) hE P (η t) (β t) t (st t ξ)
        (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩) i‖ ^ 2) μ := by
    intro i
    have hm_ci : Measurable fun ξ ↦
        clientInnovation (b := b) hE P (η t) (β t) t (st t ξ)
          (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩) i := by
      simp_rw [hci_eq i]
      exact ((hmeas_t1.2 i).sub ((hgrad_cont i).measurable.comp (hmeas_t1.1 i))).sub
        (((hmeas_t.2 i).sub ((hgrad_cont i).measurable.comp (hmeas_t.1 i))).const_smul (1 - β t))
    set R := ‖x₀‖ + ∑ u ∈ Finset.range (t + 1), η u * ((2 * u + 1 : ℕ) : ℝ) * P.G
    set M := (((2 * (t + 1) + 1 : ℕ) : ℝ) * P.G + ‖P.grad i 0‖ + P.L * R) * (1 + |1 - β t|)
    refine integrable_of_measurable_bounded ((hm_ci.norm).pow_const 2)
      (C := (max M 0) ^ 2) fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((?_: ‖_‖ ≤ M).trans (le_max_left _ _)) 2
    rw [hci_eq i ξ]
    have hxi0 := norm_fedMVR_iter_le P.hN hb hE P.boundedGrad hη0 hβ0 hβ1 x₀ ξ t i
    have hxi1 := norm_fedMVR_iter_le P.hN hb hE P.boundedGrad hη0 hβ0 hβ1 x₀ ξ (t + 1) i
    have hRle : ‖(st t ξ).iter i‖ ≤ R := by
      have hterm : 0 ≤ η t * ((2 * t + 1 : ℕ) : ℝ) * P.G := by
        have := hη0 t; have := P.hG; positivity
      dsimp only [R]; rw [Finset.sum_range_succ]; linarith
    have hgi : ∀ y : V, ‖y‖ ≤ R → ‖P.grad i y‖ ≤ ‖P.grad i 0‖ + P.L * R := fun y hy ↦ by
      have hlip := (P.smooth i).grad_lip y 0
      simp only [sub_zero] at hlip
      have := norm_sub_norm_le (P.grad i y) (P.grad i 0)
      nlinarith [P.hL.le]
    have hm0 := norm_fedMVR_mom_le P.hN hb hE P.boundedGrad η hβ0 hβ1 x₀ ξ t i
    have hm1 := norm_fedMVR_mom_le P.hN hb hE P.boundedGrad η hβ0 hβ1 x₀ ξ (t + 1) i
    have hm0_le : ((2 * t + 1 : ℕ) : ℝ) * P.G ≤ ((2 * (t + 1) + 1 : ℕ) : ℝ) * P.G := by
      push_cast; nlinarith [P.hG]
    have hA : ‖(st (t + 1) ξ).mom i - P.grad i ((st (t + 1) ξ).iter i)‖ ≤
        ((2 * (t + 1) + 1 : ℕ) : ℝ) * P.G + ‖P.grad i 0‖ + P.L * R := by
      have := norm_sub_le ((st (t + 1) ξ).mom i) (P.grad i ((st (t + 1) ξ).iter i))
      linarith [hgi _ hxi1]
    have hB : ‖(st t ξ).mom i - P.grad i ((st t ξ).iter i)‖ ≤
        ((2 * (t + 1) + 1 : ℕ) : ℝ) * P.G + ‖P.grad i 0‖ + P.L * R := by
      have := norm_sub_le ((st t ξ).mom i) (P.grad i ((st t ξ).iter i))
      linarith [hgi _ hRle]
    have htr := norm_sub_le ((st (t + 1) ξ).mom i - P.grad i ((st (t + 1) ξ).iter i))
      ((1 - β t) • ((st t ξ).mom i - P.grad i ((st t ξ).iter i)))
    rw [norm_smul, Real.norm_eq_abs] at htr
    nlinarith [abs_nonneg (1 - β t)]
  have hsum_int : Integrable (fun ξ ↦ ((N : ℝ)⁻¹) * ∑ i : Fin N,
      ‖clientInnovation (b := b) hE P (η t) (β t) t (st t ξ)
        (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩) i‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_ci i).const_mul _
  have hfub := integral_fresh_draw_eq hE P η β x₀ ht
    (fun s z ↦ ((N : ℝ)⁻¹) * ∑ i : Fin N,
      ‖clientInnovation (b := b) hE P (η t) (β t) t s z i‖ ^ 2) hsum_int
  have hstats := integrable_fedMVR_stats (T := T) hE hb P hη0 hβ0 hβ1 x₀ t
  have hstat1 : Integrable (fun ξ ↦ ‖avgMom (st t ξ)‖ ^ 2) μ := hstats.1
  have hstat3 : Integrable (fun ξ ↦ momConsensusErr (st t ξ)) μ := hstats.2.2.1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr P.hN
  have hpw : ∀ ξ,
      ∫ z, ((N : ℝ)⁻¹) * ∑ i : Fin N,
          ‖clientInnovation (b := b) hE P (η t) (β t) t (st t ξ) z i‖ ^ 2
        ∂stepMeasure (B := b * E) P.dist ≤
        2 * (β t) ^ 2 * P.σ ^ 2 / (b : ℝ) +
          2 * P.L ^ 2 / (b : ℝ) *
            ((η t) ^ 2 * ‖avgMom (st t ξ)‖ ^ 2 + (η t) ^ 2 * momConsensusErr (st t ξ)) := by
    intro ξ
    have _ := isProbabilityMeasure_stepMeasure (B := b * E) (D := P.dist)
    have hint_z : ∀ i : Fin N, Integrable (fun z ↦
        ‖clientInnovation (b := b) hE P (η t) (β t) t (st t ξ) z i‖ ^ 2)
        (stepMeasure (B := b * E) P.dist) := fun i ↦ by
      let xNext := (fedMVRStep hE P.stochGrad (η t) (β t) t (st t ξ) (ξ 0)).iter i
      have hindep : ∀ z, (fedMVRStep hE P.stochGrad (η t) (β t) t (st t ξ) z).iter i = xNext :=
        fun z ↦
          congrFun (iter_fedMVRStep_indep_draw hE P.stochGrad (η t) (β t) t (st t ξ) z (ξ 0)) i
      have hmeas_z :
          Measurable (fun z ↦ clientInnovation (b := b) hE P (η t) (β t) t (st t ξ) z i) := by
        unfold clientInnovation
        simp only [hloc, ↓reduceIte, hindep]
        exact ((measurable_batchGrad (Nat.le_mul_of_pos_right b hE) P.meas_stochGrad i
            measurable_const measurable_id).sub measurable_const).sub
          (((measurable_batchGrad (Nat.le_mul_of_pos_right b hE) P.meas_stochGrad i
            measurable_const measurable_id).sub measurable_const).const_smul _)
      set C := (P.G + ‖P.grad i xNext‖) + |1 - β t| * (P.G + ‖P.grad i ((st t ξ).iter i)‖)
      refine integrable_of_measurable_bounded ((hmeas_z.norm).pow_const 2)
        (C := (max C 0) ^ 2) fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((?_: ‖_‖ ≤ C).trans (le_max_left _ _)) 2
      unfold clientInnovation
      simp only [hloc, ↓reduceIte, hindep]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_batchGrad_le hb (Nat.le_mul_of_pos_right b hE) P.boundedGrad i _ z)
          le_rfl)) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (norm_batchGrad_le hb (Nat.le_mul_of_pos_right b hE) P.boundedGrad i _ z)
          le_rfl)) (abs_nonneg _)
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_z i]
    have hdisp := displacement_sq_fedMVRStep_local P.hN hE P.stochGrad (η t) (β t) hloc
      (st t ξ) (ξ 0)
    calc
      ((N : ℝ)⁻¹) * ∑ i : Fin N,
          ∫ z, ‖clientInnovation (b := b) hE P (η t) (β t) t (st t ξ) z i‖ ^ 2
            ∂stepMeasure (B := b * E) P.dist
          ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N,
              (2 * (β t) ^ 2 * P.σ ^ 2 / (b : ℝ) +
                2 * P.L ^ 2 / (b : ℝ) *
                  ‖(fedMVRStep hE P.stochGrad (η t) (β t) t (st t ξ) (ξ 0)).iter i -
                    (st t ξ).iter i‖ ^ 2) := by
            gcongr with i
            exact integral_norm_clientInnovation_sq_le_local hE hb P (hβ0 t) (hβ1 t) hloc
              (st t ξ) (ξ 0) i
      _ = 2 * (β t) ^ 2 * P.σ ^ 2 / (b : ℝ) +
            2 * P.L ^ 2 / (b : ℝ) *
              (((N : ℝ)⁻¹) * ∑ i : Fin N,
                ‖(fedMVRStep hE P.stochGrad (η t) (β t) t (st t ξ) (ξ 0)).iter i -
                  (st t ξ).iter i‖ ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum, mul_add]
            field_simp [hNpos.ne']
      _ = 2 * (β t) ^ 2 * P.σ ^ 2 / (b : ℝ) +
            2 * P.L ^ 2 / (b : ℝ) *
              ((η t) ^ 2 * ‖avgMom (st t ξ)‖ ^ 2 + (η t) ^ 2 * momConsensusErr (st t ξ)) := by
            rw [hdisp]
  have hLHS :
      ((N : ℝ)⁻¹) * ∑ i : Fin N,
          ∫ ξ, ‖clientInnovation (b := b) hE P (η t) (β t) t (st t ξ)
            (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩) i‖ ^ 2 ∂μ =
        ∫ ξ, ((N : ℝ)⁻¹) * ∑ i : Fin N,
          ‖clientInnovation (b := b) hE P (η t) (β t) t (st t ξ)
            (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩) i‖ ^ 2 ∂μ := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_ci i]
  have hrhs_int : Integrable (fun ξ ↦
      2 * P.L ^ 2 / (b : ℝ) *
        ((η t) ^ 2 * ‖avgMom (st t ξ)‖ ^ 2 + (η t) ^ 2 * momConsensusErr (st t ξ))) μ :=
    ((hstat1.const_mul _).add (hstat3.const_mul _)).const_mul _
  rw [hLHS, hfub.1]
  calc
    ∫ ξ, ∫ z, ((N : ℝ)⁻¹) * ∑ i : Fin N,
          ‖clientInnovation (b := b) hE P (η t) (β t) t (st t ξ) z i‖ ^ 2
        ∂stepMeasure (B := b * E) P.dist ∂μ
        ≤ ∫ ξ, (2 * (β t) ^ 2 * P.σ ^ 2 / (b : ℝ) +
            2 * P.L ^ 2 / (b : ℝ) *
              ((η t) ^ 2 * ‖avgMom (st t ξ)‖ ^ 2 + (η t) ^ 2 * momConsensusErr (st t ξ))) ∂μ :=
          integral_mono hfub.2 ((integrable_const _).add hrhs_int) hpw
    _ = 2 * (β t) ^ 2 * P.σ ^ 2 / (b : ℝ) +
          2 * P.L ^ 2 / (b : ℝ) *
            ((η t) ^ 2 * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
              (η t) ^ 2 * ∫ ξ, momConsensusErr (st t ξ) ∂μ) := by
          rw [integral_add (integrable_const _) hrhs_int,
            integral_const, probReal_univ, one_smul, integral_const_mul,
            integral_add (hstat1.const_mul _) (hstat3.const_mul _),
            integral_const_mul, integral_const_mul]

end FedMVRVariance

end Papers.arxiv_2412_11660
