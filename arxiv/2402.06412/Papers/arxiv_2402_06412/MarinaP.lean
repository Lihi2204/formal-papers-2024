module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Alexander Tyurin, Peter
   Richtárik, "Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex
   Distributed Optimization under Function Similarity", arXiv:2402.06412,
   https://arxiv.org/abs/2402.06412. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_06412/README.md.
-/

public import Papers.arxiv_2402_06412.Compressors
public import Papers.arxiv_2402_06412.FunctionalInequality
public import Papers.arxiv_2402_06412.StochasticSpaces
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# General Nonconvex Convergence Theory of `MARINA-P`

General nonconvex convergence and `s2w` communication complexity for `MARINA-P` across unbiased,
independent, and correlated compressors, concrete `SameRandK`, independent `RandK`, and `PermK`
realizations, and non-homogeneous quadratics, plus the Polyak–Łojasiewicz Lyapunov potential API
exported for `Papers.arxiv_2402_06412.MarinaPPL`.

## Main declarations

* `Papers.arxiv_2402_06412.lemma_marinap_sum_w_x`, `Papers.arxiv_2402_06412.lemma_w_sum_x`,
  `Papers.arxiv_2402_06412.lemma_w_sum_x_eq_of_zero` — shift contraction lemmas (D.6, D.7).
* `Papers.arxiv_2402_06412.marinaPLyapunov`, `Papers.arxiv_2402_06412.marinaPPLLyapunov`,
  `Papers.arxiv_2402_06412.marinaPRun_p_bounds`,
  `Papers.arxiv_2402_06412.marinaPPLLyapunov_integrable_and_integral_eq`,
  `Papers.arxiv_2402_06412.marinaPPLLyapunov_one_step_le` — nonconvex and PŁ Lyapunov
  potentials and one-step expectation bounds.
* `Papers.arxiv_2402_06412.thm_marinap_gen_a_mul`,
  `Papers.arxiv_2402_06412.thm_marinap_gen_a` — nonconvex Lyapunov potential & rate (Thm. D.1).
* `Papers.arxiv_2402_06412.thm_marinap_gen_indep_compressors`,
  `Papers.arxiv_2402_06412.remark_marinap_gen_unbiased`,
  `Papers.arxiv_2402_06412.remark_marinap_gen_correlated_zero`,
  `Papers.arxiv_2402_06412.permK_probSpace_exists`,
  `Papers.arxiv_2402_06412.thm_marinap_gen_3comp`, `Papers.arxiv_2402_06412.thm_marinap_gen` —
  compressor & concrete convergence rates (Theorems D.8, D.2, 4.6).
* `Papers.arxiv_2402_06412.cor_main_corollary_3comp`,
  `Papers.arxiv_2402_06412.cor_main_corollary`,
  `Papers.arxiv_2402_06412.remark_comm_complexity_la_zero`,
  `Papers.arxiv_2402_06412.eq_non_homog_quad`,
  `Papers.arxiv_2402_06412.eq_non_homog_quad_smul_one` — `s2w` complexity & quadratic bounds.

## Source correspondence

* `arXiv:2402.06412` (`neurips_2024.tex`): `\label{sec:convergence}`,
  `\label{thm:marinap_gen_indep_compressors}`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2402_06412

/-! ### 1. Primal shift contraction lemmas along `MARINA-P` -/

private lemma integrable_sub_and_grad_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {L fStar : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hSmooth : IsSmooth L F)
    (hBound : IsBoundedBelowBy fStar F) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_m : Measurable X) (hX_L2 : MemLp X 2 P) :
    Integrable (fun s ↦ F (X s) - fStar) P ∧ Integrable (fun s ↦ ‖gradient F (X s)‖ ^ 2) P := by
  let c0 : ℝ := F 0 - fStar + (1 / 2 : ℝ) * ‖gradient F 0‖ ^ 2; let c1 : ℝ := (1 + L) / 2
  have hF_int : Integrable (fun s ↦ F (X s) - fStar) P := by
    refine ((integrable_const c0).add ((hX_L2.integrable_norm_pow (by norm_num)).const_mul
      c1)).mono' ((hSmooth.differentiable.continuous.measurable.comp hX_m).sub
        measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hBound.le (X s)))]
    have hup := hSmooth.apply_le_add_inner_add_half_mul_norm_sq 0 (X s); rw [sub_zero] at hup
    have hcs : ⟪gradient F 0, X s⟫_ℝ ≤ ‖gradient F 0‖ * ‖X s‖ := real_inner_le_norm _ _
    change F (X s) - fStar ≤ c0 + c1 * ‖X s‖ ^ 2; dsimp only [c0, c1]
    nlinarith [sq_nonneg (‖gradient F 0‖ - ‖X s‖)]
  exact ⟨hF_int, (hF_int.const_mul (2 * L)).mono'
    ((((TauCeti.measurable_gradient F).comp hX_m).norm).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm ▸
      hSmooth.norm_gradient_sq_le_two_mul_sub hBound (X s))⟩

private lemma marinaPRun_meas_and_shift_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} {p ω_P LA LB γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {c : ℕ → Ω → Bool}
    {C : ℕ → Fin n → Compressor Ω d} (hF : FunctionalInequality LA LB f)
    (hRand : IsMarinaPRandomness P p c C) (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (st0 : MarinaPState n d) (t : ℕ) :
    Measurable (fun s ↦ (marinaPRun f γ c C st0 t s).x) ∧
      MemLp (fun s ↦ (marinaPRun f γ c C st0 t s).x) 2 P ∧
      (∀ i, Integrable (fun s ↦
        ‖(marinaPRun f γ c C st0 t s).w i - (marinaPRun f γ c C st0 t s).x‖ ^ 2) P) ∧
      Integrable (fun s ↦
        ‖avgVec (marinaPRun f γ c C st0 t s).w - (marinaPRun f γ c C st0 t s).x‖ ^ 2) P := by
  rcases isMarinaPRandomness_iff.mp hRand with ⟨ℱ, _, _, _, hle, hstep, hind, hcoin, hCm⟩
  obtain ⟨hx_m, _, _, hx_L2, hw_L2, _⟩ :=
    marinaPRun_measurable_and_memLp (γ := γ) hle hstep hind hcoin hCm hF hC st0 t
  have hwBar_L2 : MemLp (fun s ↦ avgVec (marinaPRun f γ c C st0 t s).w) 2 P := by
    simp only [avgVec_apply]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ hw_L2 i).const_smul (n : ℝ)⁻¹
  exact ⟨hx_m.mono (hle t).1 le_rfl, hx_L2, fun i ↦ ((hw_L2 i).sub hx_L2).integrable_norm_pow
    (by norm_num), (hwBar_L2.sub hx_L2).integrable_norm_pow (by norm_num)⟩

private lemma marinaPRun_next_step_data {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {p ω_P LA LB γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {c : ℕ → Ω → Bool}
    {C : ℕ → Fin n → Compressor Ω d} (hF : FunctionalInequality LA LB f)
    (hRand : IsMarinaPRandomness P p c C) (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (st0 : MarinaPState n d) (t : ℕ) :
    ∃ (ℱ _mCoin mComp : ℕ → MeasurableSpace Ω),
      ℱ t ≤ mΩ ∧ mComp t ≤ mΩ ∧ ProbabilityTheory.iIndep (![ℱ t, _mCoin t, mComp t]) P ∧
      IsBernoulliCoin (_mCoin t) P p (c t) ∧
      (∀ i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
        (@Prod.instMeasurableSpace Ω _ (mComp t) _) _ (Function.uncurry (C t i))) ∧
      @Measurable Ω _ (ℱ t) _ (fun s ↦ (marinaPRun f γ c C st0 t s).x) ∧
      @Measurable Ω _ (ℱ t) _ (fun s ↦ (marinaPRun f γ c C st0 (t + 1) s).x) ∧
      (∀ i, @Measurable Ω _ (ℱ t) _ (fun s ↦ (marinaPRun f γ c C st0 t s).w i)) ∧
      MemLp (fun s ↦ (marinaPRun f γ c C st0 t s).x) 2 P ∧
      MemLp (fun s ↦ (marinaPRun f γ c C st0 (t + 1) s).x) 2 P ∧
      (∀ i, MemLp (fun s ↦ (marinaPRun f γ c C st0 t s).w i) 2 P) := by
  rcases isMarinaPRandomness_iff.mp hRand with ⟨ℱ, mCoin, mComp, _, hle, hstep, hind, hcoin, hCm⟩
  obtain ⟨hx_m, hw_m, hg_m, hx_L2, hw_L2, _⟩ :=
    marinaPRun_measurable_and_memLp (γ := γ) hle hstep hind hcoin hCm hF hC st0 t
  have hx1_m : @Measurable Ω _ (ℱ t) _ (fun s ↦ (marinaPRun f γ c C st0 (t + 1) s).x) := by
    rw [show (fun s ↦ (marinaPRun f γ c C st0 (t + 1) s).x) = fun s ↦ (marinaPRun f γ c C st0
        t s).x - γ • avgVec (fun i ↦ gradient (f i) ((marinaPRun f γ c C st0 t s).w i)) by
      ext s i; simp only [marinaPRun_succ, marinaPStep_x]]
    let _ : MeasurableSpace Ω := ℱ t; exact hx_m.sub (hg_m.const_smul γ)
  exact ⟨ℱ, mCoin, mComp, (hle t).1, (hle t).2.2, hind t, hcoin t, hCm t, hx_m, hx1_m, hw_m,
    hx_L2, (marinaPRun_measurable_and_memLp (γ := γ) hle hstep hind hcoin hCm hF hC st0
      (t + 1)).2.2.2.1, hw_L2⟩

/-- Worker-averaged shift-error bound: along `MARINA-P` with
`C t i ∈ 𝕌(ω_P)`, `(1 / n) ∑_i 𝔼[‖w_i^{t+1} - x^{t+1}‖^2]` contracts by `(1 - p)`. -/
theorem lemma_marinap_sum_w_x {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {p ω_P LA LB : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (γ : ℝ) {c : ℕ → Ω → Bool}
    {C : ℕ → Fin n → Compressor Ω d} (hF : FunctionalInequality LA LB f)
    (hRand : IsMarinaPRandomness P p c C) (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (st0 : MarinaPState n d) (t : ℕ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(marinaPRun f γ c C st0 (t + 1) s).w i -
          (marinaPRun f γ c C st0 (t + 1) s).x‖ ^ 2 ∂P ≤
      (1 - p) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(marinaPRun f γ c C st0 t s).w i -
          (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P) +
      (1 - p) * ω_P * ∫ s, ‖(marinaPRun f γ c C st0 (t + 1) s).x -
          (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P := by
  obtain ⟨_, _, _, hle1, hle2, hind, hcoin, hCm, hx_m, hx1_m, hw_m, hx_L2, hx1_L2, hw_L2⟩ :=
    marinaPRun_next_step_data (γ := γ) hF hRand hC st0 t
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
    simpa only [marinaPRun_succ, marinaPStep_w] using primal_w_step_unbiased hle1 hle2 hind hcoin
      (hCm i) (hC t i) hx_m hx1_m (hw_m i) hx_L2 hx1_L2 (hw_L2 i))
    (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq ?_
  simp_rw [← marinaPRun_succ]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Mean-shift expectation bound for `{C t i}_{i=1}^n ∈ ℙ(θ)`:
`𝔼[‖w^{t+1} - x^{t+1}‖^2] ≤ (1 - p) 𝔼[‖w^t - x^t‖^2] + (1 - p) θ 𝔼[‖x^{t+1} - x^t‖^2]`. -/
theorem lemma_w_sum_x {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {p ω_P θ LA LB : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (γ : ℝ) {c : ℕ → Ω → Bool}
    {C : ℕ → Fin n → Compressor Ω d} (hF : FunctionalInequality LA LB f)
    (hRand : IsMarinaPRandomness P p c C) (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    {t : ℕ} (hCorr : IsCorrelatedCompressorFamily P θ (C t)) (st0 : MarinaPState n d) :
    ∫ s, ‖avgVec (marinaPRun f γ c C st0 (t + 1) s).w -
        (marinaPRun f γ c C st0 (t + 1) s).x‖ ^ 2 ∂P ≤
      (1 - p) * ∫ s, ‖avgVec (marinaPRun f γ c C st0 t s).w -
        (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P +
      (1 - p) * θ * ∫ s, ‖(marinaPRun f γ c C st0 (t + 1) s).x -
        (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P := by
  obtain ⟨_, _, _, hle1, hle2, hind, hcoin, hCm, hx_m, hx1_m, hw_m, hx_L2, hx1_L2, hw_L2⟩ :=
    marinaPRun_next_step_data (γ := γ) hF hRand hC st0 t
  have hw0 : (fun s ↦ avgVec fun i ↦ (marinaPRun f γ c C st0 t s).w i) =
      fun s ↦ avgVec (marinaPRun f γ c C st0 t s).w := rfl
  have hw1 : ∀ s, (fun i ↦ if c t s = true then (marinaPRun f γ c C st0 (t + 1) s).x
      else (marinaPRun f γ c C st0 t s).w i + C t i s ((marinaPRun f γ c C st0 (t + 1) s).x -
        (marinaPRun f γ c C st0 t s).x)) = (marinaPRun f γ c C st0 (t + 1) s).w :=
    fun s ↦ by ext i j; simp [marinaPStep_w]
  simpa only [hw0, hw1] using primal_w_step_correlated hn hle1 hle2 hind hcoin hCm hCorr hx_m hx1_m
    hw_m hx_L2 hx1_L2 hw_L2

/-- Exact mean-shift identity `𝔼[‖w^{t+1} - x^{t+1}‖^2] = (1 - p) 𝔼[‖w^t - x^t‖^2]`
along `MARINA-P` when `{C t i}_{i=1}^n ∈ ℙ(0)`. -/
theorem lemma_w_sum_x_eq_of_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {p ω_P LA LB : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (γ : ℝ) {c : ℕ → Ω → Bool}
    {C : ℕ → Fin n → Compressor Ω d} (hF : FunctionalInequality LA LB f)
    (hRand : IsMarinaPRandomness P p c C) (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    {t : ℕ} (hCorr : IsCorrelatedCompressorFamily P 0 (C t)) (st0 : MarinaPState n d) :
    ∫ s, ‖avgVec (marinaPRun f γ c C st0 (t + 1) s).w -
        (marinaPRun f γ c C st0 (t + 1) s).x‖ ^ 2 ∂P =
      (1 - p) * ∫ s, ‖avgVec (marinaPRun f γ c C st0 t s).w -
        (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P := by
  obtain ⟨_, _, _, hle1, hle2, hind, hcoin, hCm, hx_m, hx1_m, hw_m, hx_L2, hx1_L2, hw_L2⟩ :=
    marinaPRun_next_step_data (γ := γ) hF hRand hC st0 t
  have hw0 : (fun s ↦ avgVec fun i ↦ (marinaPRun f γ c C st0 t s).w i) =
      fun s ↦ avgVec (marinaPRun f γ c C st0 t s).w := rfl
  have hw1 : ∀ s, (fun i ↦ if c t s = true then (marinaPRun f γ c C st0 (t + 1) s).x
      else (marinaPRun f γ c C st0 t s).w i + C t i s ((marinaPRun f γ c C st0 (t + 1) s).x -
        (marinaPRun f γ c C st0 t s).x)) = (marinaPRun f γ c C st0 (t + 1) s).w :=
    fun s ↦ by ext i j; simp [marinaPStep_w]
  simpa only [hw0, hw1] using primal_w_step_correlated_eq_of_zero hn hle1 hle2 hind hcoin hCm hCorr
    hx_m hx1_m hw_m hx_L2 hx1_L2 hw_L2

/-! ### 2. General nonconvex & PŁ Lyapunov potentials and unified descent infrastructure -/

private noncomputable def marinaPWeightedGap {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ κ LA LB : ℝ) (st : MarinaPState n d) : ℝ :=
  avgObj f st.x - fStar + (κ * γ * LA ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.w i - st.x‖ ^ 2) +
    (κ * γ * LB ^ 2) * ‖avgVec st.w - st.x‖ ^ 2

private lemma marinaPWeightedGap_eq_initGap {n d : ℕ} (hn : 0 < n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (fStar γ κ LA LB : ℝ) {st0 : MarinaPState n d}
    (hw0 : ∀ i, st0.w i = st0.x) :
    marinaPWeightedGap f fStar γ κ LA LB st0 = initGap (avgObj f) fStar st0.x := by
  simp only [marinaPWeightedGap, initGap_apply, (funext hw0 : st0.w = fun _ ↦ st0.x),
    avgVec_const hn, sub_self, norm_zero, sq, mul_zero, Finset.sum_const_zero, add_zero]

private lemma marinaPWeightedGap_nonneg {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar γ κ LA LB : ℝ} (hb : IsBoundedBelowBy fStar (avgObj f)) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    (st : MarinaPState n d) : 0 ≤ marinaPWeightedGap f fStar γ κ LA LB st := by
  have h1 : 0 ≤ avgObj f st.x - fStar := sub_nonneg.mpr (hb.le st.x)
  have h2 : 0 ≤ ∑ i : Fin n, ‖st.w i - st.x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  dsimp only [marinaPWeightedGap]; positivity

/-- Nonconvex Lyapunov potential for `MARINA-P`:
`f(x) - f^* + (γ LA^2 / (2p)) ((1/n) ∑_i ‖w_i - x‖^2) + (γ LB^2 / (2p)) ‖avgVec w - x‖^2`. -/
noncomputable def marinaPLyapunov {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ p LA LB : ℝ) (st : MarinaPState n d) : ℝ :=
  avgObj f st.x - fStar +
    (γ * LA ^ 2 / (2 * p)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.w i - st.x‖ ^ 2) +
    (γ * LB ^ 2 / (2 * p)) * ‖avgVec st.w - st.x‖ ^ 2

/-- Unapplied defining equation for `marinaPLyapunov`. -/
theorem marinaPLyapunov_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ p LA LB : ℝ) :
    marinaPLyapunov f fStar γ p LA LB = fun st ↦ avgObj f st.x - fStar +
      (γ * LA ^ 2 / (2 * p)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.w i - st.x‖ ^ 2) +
      (γ * LB ^ 2 / (2 * p)) * ‖avgVec st.w - st.x‖ ^ 2 := by ext st; rfl

@[simp]
theorem marinaPLyapunov_apply {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ p LA LB : ℝ) (st : MarinaPState n d) :
    marinaPLyapunov f fStar γ p LA LB st = avgObj f st.x - fStar +
      (γ * LA ^ 2 / (2 * p)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.w i - st.x‖ ^ 2) +
      (γ * LB ^ 2 / (2 * p)) * ‖avgVec st.w - st.x‖ ^ 2 := by unfold marinaPLyapunov; rfl

private lemma marinaPLyapunov_eq_weightedGap {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ p LA LB : ℝ) (st : MarinaPState n d) :
    marinaPLyapunov f fStar γ p LA LB st = marinaPWeightedGap f fStar γ (1 / (2 * p)) LA LB st := by
  simp only [marinaPLyapunov_apply, marinaPWeightedGap]; congr 2 <;> ring

/-- If `∀ i, st0.w i = st0.x` and `0 < n`, `marinaPLyapunov` equals `initGap`. -/
theorem marinaPLyapunov_eq_initGap {n d : ℕ} (hn : 0 < n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (fStar γ p LA LB : ℝ) {st0 : MarinaPState n d}
    (hw0 : ∀ i, st0.w i = st0.x) :
    marinaPLyapunov f fStar γ p LA LB st0 = initGap (avgObj f) fStar st0.x :=
  (marinaPLyapunov_eq_weightedGap ..).trans (marinaPWeightedGap_eq_initGap hn _ _ _ _ _ _ hw0)

/-- Nonnegativity of `marinaPLyapunov` when `avgObj f` is bounded below by `fStar`, `0 ≤ γ, p`. -/
theorem marinaPLyapunov_nonneg {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar γ p LA LB : ℝ} (hb : IsBoundedBelowBy fStar (avgObj f)) (hγ : 0 ≤ γ) (hp : 0 ≤ p)
    (st : MarinaPState n d) : 0 ≤ marinaPLyapunov f fStar γ p LA LB st :=
  (marinaPLyapunov_eq_weightedGap ..) ▸ marinaPWeightedGap_nonneg hb hγ (by positivity) st

/-- PŁ Lyapunov potential (`\label{thm:marinap_pl_gen}`, L1242–1243):
`f(x) - f^* + (γ LA^2 / p) ((1/n) ∑_i ‖w_i - x‖^2) + (γ LB^2 / p) ‖avgVec w - x‖^2`. -/
noncomputable def marinaPPLLyapunov {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ p LA LB : ℝ) (st : MarinaPState n d) : ℝ :=
  avgObj f st.x - fStar + (γ * LA ^ 2 / p) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.w i - st.x‖ ^ 2) +
    (γ * LB ^ 2 / p) * ‖avgVec st.w - st.x‖ ^ 2

/-- Unapplied defining equation for `marinaPPLLyapunov`. -/
theorem marinaPPLLyapunov_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ p LA LB : ℝ) :
    marinaPPLLyapunov f fStar γ p LA LB = fun st ↦ avgObj f st.x - fStar +
      (γ * LA ^ 2 / p) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.w i - st.x‖ ^ 2) +
      (γ * LB ^ 2 / p) * ‖avgVec st.w - st.x‖ ^ 2 := by ext st; rfl

@[simp]
theorem marinaPPLLyapunov_apply {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ p LA LB : ℝ) (st : MarinaPState n d) :
    marinaPPLLyapunov f fStar γ p LA LB st = avgObj f st.x - fStar +
      (γ * LA ^ 2 / p) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖st.w i - st.x‖ ^ 2) +
      (γ * LB ^ 2 / p) * ‖avgVec st.w - st.x‖ ^ 2 := by unfold marinaPPLLyapunov; rfl

private lemma marinaPPLLyapunov_eq_weightedGap {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar γ p LA LB : ℝ) (st : MarinaPState n d) :
    marinaPPLLyapunov f fStar γ p LA LB st = marinaPWeightedGap f fStar γ (1 / p) LA LB st := by
  simp only [marinaPPLLyapunov_apply, marinaPWeightedGap]; congr 2 <;> ring

/-- If `∀ i, st0.w i = st0.x` and `0 < n`, `marinaPPLLyapunov` equals `initGap`. -/
theorem marinaPPLLyapunov_eq_initGap {n d : ℕ} (hn : 0 < n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (fStar γ p LA LB : ℝ) {st0 : MarinaPState n d}
    (hw0 : ∀ i, st0.w i = st0.x) :
    marinaPPLLyapunov f fStar γ p LA LB st0 = initGap (avgObj f) fStar st0.x :=
  (marinaPPLLyapunov_eq_weightedGap ..).trans (marinaPWeightedGap_eq_initGap hn _ _ _ _ _ _ hw0)

/-- Nonnegativity of `marinaPPLLyapunov` when `avgObj f` is bounded below by `fStar`, `0 ≤ γ, p`. -/
theorem marinaPPLLyapunov_nonneg {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar γ p LA LB : ℝ} (hb : IsBoundedBelowBy fStar (avgObj f)) (hγ : 0 ≤ γ) (hp : 0 ≤ p)
    (st : MarinaPState n d) : 0 ≤ marinaPPLLyapunov f fStar γ p LA LB st :=
  (marinaPPLLyapunov_eq_weightedGap ..) ▸ marinaPWeightedGap_nonneg hb hγ (by positivity) st

/-- Probability bounds `0 < p ≤ 1` extracted from `IsMarinaPRandomness P p c C`. -/
theorem marinaPRun_p_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {p : ℝ} {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hRand : IsMarinaPRandomness P p c C) : 0 < p ∧ p ≤ 1 := by
  rcases isMarinaPRandomness_iff.mp hRand with ⟨_, _, _, _, _, _, _, hcoin, _⟩
  exact ⟨(hcoin 0).pos, (hcoin 0).le_one⟩

private lemma marinaP_step_quad_nonneg {L A γ : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) (hγ0 : 0 < γ)
    (hγ1 : γ * (L + Real.sqrt A) ≤ 1) : 0 ≤ 1 / (2 * γ) - L / 2 - (γ / 2) * A := by
  have hquad : A * γ ^ 2 + L * γ ≤ 1 := by
    rcases eq_or_lt_of_le (add_nonneg (Real.sqrt_nonneg A) hL) with hz | hp
    · simp [(Real.sqrt_eq_zero hA).mp (by linarith [Real.sqrt_nonneg A]),
        (by linarith [Real.sqrt_nonneg A] : L = 0)]
    · exact lemma_step_size hA hL hp hγ0.le (by rw [le_div_iff₀ hp]; linarith)
  rw [show 1 / (2 * γ) - L / 2 - (γ / 2) * A = (1 - (A * γ ^ 2 + L * γ)) / (2 * γ) by
    field_simp [hγ0.ne']; ring]
  exact div_nonneg (by linarith) (by positivity)

private lemma marinaP_page_expected_descent {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {L fStar p ω_P LA LB γ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality LA LB f) (hRand : IsMarinaPRandomness P p c C)
    (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i)) (hγ : 0 < γ)
    (st0 : MarinaPState n d) (t : ℕ) :
    ∫ s, (avgObj f ((marinaPRun f γ c C st0 (t + 1) s).x) - fStar) ∂P ≤
      ∫ s, (avgObj f ((marinaPRun f γ c C st0 t s).x) - fStar) ∂P -
        (γ / 2) * ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P -
        (1 / (2 * γ) - L / 2) * ∫ s, ‖(marinaPRun f γ c C st0 (t + 1) s).x -
          (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P +
        (γ / 2) * LA ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ s, ‖(marinaPRun f γ c C st0 t s).w i - (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P) +
        (γ / 2) * LB ^ 2 * ∫ s, ‖avgVec (marinaPRun f γ c C st0 t s).w -
          (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P := by
  obtain ⟨hx_m, hx_L2, hw_int, hwBar_int⟩ :=
    marinaPRun_meas_and_shift_integrable (γ := γ) hF hRand hC st0 t
  obtain ⟨hx1_m, hx1_L2, _, _⟩ :=
    marinaPRun_meas_and_shift_integrable (γ := γ) hF hRand hC st0 (t + 1)
  obtain ⟨hδ_int, hgrad_int⟩ := integrable_sub_and_grad_sq_of_memLp hSmooth hBound hx_m hx_L2
  obtain ⟨hδ1_int, _⟩ := integrable_sub_and_grad_sq_of_memLp hSmooth hBound hx1_m hx1_L2
  have ht2 := hgrad_int.const_mul (γ / 2)
  have ht3 := ((hx1_L2.sub hx_L2).integrable_norm_pow (by norm_num)).const_mul (1 / (2 * γ) - L / 2)
  have ht4 := ((integrable_sum_finset Finset.univ fun i _ ↦ hw_int i).const_mul (n : ℝ)⁻¹).const_mul
    ((γ / 2) * LA ^ 2)
  have ht5 := hwBar_int.const_mul ((γ / 2) * LB ^ 2)
  have h5 := integral_add (((hδ_int.sub ht2).sub ht3).add ht4) ht5
  have h4 := integral_add ((hδ_int.sub ht2).sub ht3) ht4
  have h3 := integral_sub (hδ_int.sub ht2) ht3; have h2 := integral_sub hδ_int ht2
  simp only [Pi.add_apply, Pi.sub_apply] at h5 h4 h3 h2
  refine (integral_mono hδ1_int ((((hδ_int.sub ht2).sub ht3).add ht4).add ht5) fun s ↦ by
    have hpage := lemma_page hSmooth hγ (show (marinaPRun f γ c C st0 (t + 1) s).x =
      (marinaPRun f γ c C st0 t s).x -
        γ • avgVec (fun i ↦ gradient (f i) ((marinaPRun f γ c C st0 t s).w i)) by
      rw [marinaPRun_succ, marinaPStep_x])
    have hmul := mul_le_mul_of_nonneg_left (hF.norm_avgVec_gradient_sub_gradient_avgObj_sq_le hn
      (marinaPRun f γ c C st0 t s).x (marinaPRun f γ c C st0 t s).w) (by positivity : 0 ≤ γ / 2)
    dsimp only [Pi.add_apply, Pi.sub_apply]; linarith).trans_eq ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [h5, h4, h3, h2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_sum_finset Finset.univ fun i _ ↦ hw_int i]

private lemma marinaPWeightedGap_integrable_and_grad {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} {L fStar p ω_P LA LB : ℝ} (γ κ : ℝ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {c : ℕ → Ω → Bool}
    {C : ℕ → Fin n → Compressor Ω d} (hSmooth : IsSmooth L (avgObj f))
    (hBound : IsBoundedBelowBy fStar (avgObj f)) (hF : FunctionalInequality LA LB f)
    (hRand : IsMarinaPRandomness P p c C) (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (st0 : MarinaPState n d) (t : ℕ) :
    Integrable (fun s ↦ avgObj f ((marinaPRun f γ c C st0 t s).x) - fStar) P ∧
      Integrable (fun s ↦ ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2) P ∧
      Integrable (fun s ↦ marinaPWeightedGap f fStar γ κ LA LB (marinaPRun f γ c C st0 t s)) P ∧
      ∫ s, marinaPWeightedGap f fStar γ κ LA LB (marinaPRun f γ c C st0 t s) ∂P =
        ∫ s, (avgObj f ((marinaPRun f γ c C st0 t s).x) - fStar) ∂P +
          (κ * γ * LA ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ s, ‖(marinaPRun f γ c C st0 t s).w i - (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P) +
          (κ * γ * LB ^ 2) * ∫ s, ‖avgVec (marinaPRun f γ c C st0 t s).w -
            (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P := by
  obtain ⟨hx_m, hx_L2, hw_int, hwBar_int⟩ :=
    marinaPRun_meas_and_shift_integrable (γ := γ) hF hRand hC st0 t
  obtain ⟨hδ_int, hgrad_int⟩ := integrable_sub_and_grad_sq_of_memLp hSmooth hBound hx_m hx_L2
  have ht2 := ((integrable_sum_finset Finset.univ fun i _ ↦ hw_int i).const_mul (n : ℝ)⁻¹).const_mul
    (κ * γ * LA ^ 2)
  have ht3 := hwBar_int.const_mul (κ * γ * LB ^ 2)
  have h3 := integral_add (hδ_int.add ht2) ht3; have h2 := integral_add hδ_int ht2
  simp only [Pi.add_apply] at h3 h2; refine ⟨hδ_int, hgrad_int, (hδ_int.add ht2).add ht3, ?_⟩
  dsimp only [marinaPWeightedGap]
  rw [h3, h2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sum_finset Finset.univ fun i _ ↦ hw_int i]

private lemma marinaPWeightedGap_one_step_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {L fStar p ω_P θ LA LB γ κ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality LA LB f) (hRand : IsMarinaPRandomness P p c C)
    (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i)) {t : ℕ}
    (hCorr : IsCorrelatedCompressorFamily P θ (C t)) (hγ₀ : 0 < γ) (hκ : 0 ≤ κ)
    (hquad : γ * (L + Real.sqrt (2 * κ * (1 - p) * (LA ^ 2 * ω_P + LB ^ 2 * θ))) ≤ 1)
    (st0 : MarinaPState n d) :
    ∫ s, marinaPWeightedGap f fStar γ κ LA LB (marinaPRun f γ c C st0 (t + 1) s) ∂P ≤
      ∫ s, (avgObj f ((marinaPRun f γ c C st0 t s).x) - fStar) ∂P -
        (γ / 2) * ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P +
      (γ * LA ^ 2 * (1 / 2 + κ * (1 - p))) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ s, ‖(marinaPRun f γ c C st0 t s).w i - (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P) +
      (γ * LB ^ 2 * (1 / 2 + κ * (1 - p))) * ∫ s, ‖avgVec (marinaPRun f γ c C st0 t s).w -
        (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P := by
  have hA_nn : 0 ≤ 2 * κ * (1 - p) * (LA ^ 2 * ω_P + LB ^ 2 * θ) := mul_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr (marinaPRun_p_bounds hRand).2))
    (add_nonneg (mul_nonneg (sq_nonneg _) (hC t ⟨0, hn⟩).nonneg) (mul_nonneg (sq_nonneg _)
      hCorr.nonneg))
  rw [(marinaPWeightedGap_integrable_and_grad γ κ hSmooth hBound hF hRand hC st0 (t + 1)).2.2.2]
  have hpage := marinaP_page_expected_descent hn hSmooth hBound hF hRand hC hγ₀ st0 t
  have hmulA := mul_le_mul_of_nonneg_left (lemma_marinap_sum_w_x hn γ hF hRand hC st0 t)
    (by positivity : 0 ≤ κ * γ * LA ^ 2)
  have hmulB := mul_le_mul_of_nonneg_left (lemma_w_sum_x hn γ hF hRand hC hCorr st0)
    (by positivity : 0 ≤ κ * γ * LB ^ 2)
  have hDX : 0 ≤ ∫ s, ‖(marinaPRun f γ c C st0 (t + 1) s).x -
      (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hdrop := mul_nonneg (marinaP_step_quad_nonneg hSmooth.nonneg hA_nn hγ₀ hquad) hDX
  set WA := (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(marinaPRun f γ c C st0 t s).w i -
    (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P
  set WB := ∫ s, ‖avgVec (marinaPRun f γ c C st0 t s).w - (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P
  set DX := ∫ s, ‖(marinaPRun f γ c C st0 (t + 1) s).x - (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P
  linarith

/-- Integrability and expectation decomposition of `marinaPPLLyapunov` along `marinaPRun`. -/
theorem marinaPPLLyapunov_integrable_and_integral_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} {L fStar p ω_P LA LB γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {c : ℕ → Ω → Bool}
    {C : ℕ → Fin n → Compressor Ω d} (hSmooth : IsSmooth L (avgObj f))
    (hBound : IsBoundedBelowBy fStar (avgObj f)) (hF : FunctionalInequality LA LB f)
    (hRand : IsMarinaPRandomness P p c C) (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i))
    (st0 : MarinaPState n d) (t : ℕ) :
    Integrable (fun s ↦ avgObj f ((marinaPRun f γ c C st0 t s).x) - fStar) P ∧
      Integrable (fun s ↦ marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s)) P ∧
      ∫ s, marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s) ∂P =
        ∫ s, (avgObj f ((marinaPRun f γ c C st0 t s).x) - fStar) ∂P +
          (γ * LA ^ 2 / p) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ s, ‖(marinaPRun f γ c C st0 t s).w i -
              (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P) +
          (γ * LB ^ 2 / p) * ∫ s, ‖avgVec (marinaPRun f γ c C st0 t s).w -
            (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P := by
  obtain ⟨hδ, _, hInt, hEq⟩ :=
    marinaPWeightedGap_integrable_and_grad γ (1 / p) hSmooth hBound hF hRand hC st0 t
  simp_rw [← marinaPPLLyapunov_eq_weightedGap] at hInt hEq
  exact ⟨hδ, hInt, hEq.trans (by ring)⟩

/-- One-step expected descent bound for `marinaPPLLyapunov` along `marinaPRun`. -/
theorem marinaPPLLyapunov_one_step_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {L fStar p ω_P θ LA LB γ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality LA LB f) (hRand : IsMarinaPRandomness P p c C)
    (hC : ∀ k i, IsUnbiasedCompressor P ω_P (C k i)) {t : ℕ}
    (hCorr : IsCorrelatedCompressorFamily P θ (C t)) (hγ₀ : 0 < γ)
    (hquad : γ * (L + Real.sqrt (2 * (LA ^ 2 * ω_P + LB ^ 2 * θ) * (1 / p - 1))) ≤ 1)
    (st0 : MarinaPState n d) :
    ∫ s, marinaPPLLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 (t + 1) s) ∂P ≤
      ∫ s, (avgObj f ((marinaPRun f γ c C st0 t s).x) - fStar) ∂P -
        (γ / 2) * ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P +
      (γ * LA ^ 2 * (1 / 2 + (1 / p) * (1 - p))) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ s, ‖(marinaPRun f γ c C st0 t s).w i -
          (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P) +
      (γ * LB ^ 2 * (1 / 2 + (1 / p) * (1 - p))) *
        ∫ s, ‖avgVec (marinaPRun f γ c C st0 t s).w -
          (marinaPRun f γ c C st0 t s).x‖ ^ 2 ∂P := by
  obtain ⟨hp0, _⟩ := marinaPRun_p_bounds hRand
  have hrew : 2 * (1 / p) * (1 - p) * (LA ^ 2 * ω_P + LB ^ 2 * θ) =
      2 * (LA ^ 2 * ω_P + LB ^ 2 * θ) * (1 / p - 1) := by field_simp [hp0.ne']
  simpa only [marinaPPLLyapunov_eq_weightedGap] using
    marinaPWeightedGap_one_step_le hn hSmooth hBound hF hRand hC hCorr hγ₀ (by positivity)
      (hrew.symm ▸ hquad) st0

private lemma thm_marinap_gen_a_stationarity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d T : ℕ} {ω_P LA LB γ ε : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {c : ℕ → Ω → Bool}
    {C : ℕ → Fin n → Compressor Ω d} {p : ℝ} (hF : FunctionalInequality LA LB f)
    (hRand : IsMarinaPRandomness P p c C) (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (st0 : MarinaPState n d) (hT : 1 ≤ T)
    (hint : ∀ t, Integrable (fun s ↦ ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2) P)
    (havg : (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
        ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P) ≤ ε) :
    (∃ tBest < T, IsEpsStationary P (avgObj f) ε
      (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
    IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))))
      (avgObj f) ε (fun q ↦ (marinaPRun f γ c C st0 q.2.1 q.1).x) := by
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.one_pos hT
  obtain ⟨tBest, ht_mem, ht_min⟩ := Finset.exists_min_image (Finset.range T)
    (fun k ↦ ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 k s).x)‖ ^ 2 ∂P)
    (Finset.nonempty_range_iff.mpr hT_pos.ne')
  have hmin_le : (T : ℝ) * ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 tBest s).x)‖ ^ 2 ∂P
      ≤ ∑ k ∈ Finset.range T,
        ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 k s).x)‖ ^ 2 ∂P := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum ht_min
  let _ : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT_pos
  let μT : Measure (Fin T) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))
  let _ : IsProbabilityMeasure μT :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let gProd : Ω × Fin T → ℝ :=
    fun q ↦ ‖gradient (avgObj f) ((marinaPRun f γ c C st0 q.2.1 q.1).x)‖ ^ 2
  have hgProd_meas : Measurable gProd := by
    rw [show gProd = fun q : Ω × Fin T ↦ ∑ idx : Fin T,
        (Set.univ ×ˢ ({idx} : Set (Fin T))).indicator (fun r : Ω × Fin T ↦
          ‖gradient (avgObj f) ((marinaPRun f γ c C st0 idx.1 r.1).x)‖ ^ 2) q by
      ext ⟨s, idx₀⟩; rw [Finset.sum_eq_single idx₀] <;> simp +contextual [gProd, Ne.symm]]
    refine Finset.measurable_sum Finset.univ fun idx _ ↦ ?_
    obtain ⟨hx_m, _, _, _⟩ := marinaPRun_meas_and_shift_integrable (γ := γ) hF hRand hC st0 idx.1
    exact ((((TauCeti.measurable_gradient (avgObj f)).comp
      (hx_m.comp measurable_fst)).norm).pow_const 2).indicator
      (MeasurableSet.univ.prod (measurableSet_singleton idx))
  have hgProd_int : Integrable gProd (P.prod μT) :=
    (integrable_prod_iff' hgProd_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun idx ↦ hint idx.1, by
        dsimp only [μT]; rw [← Finset.coe_univ]; exact Finset.integrable_uniformOn_finset _ _⟩
  refine ⟨⟨tBest, Finset.mem_range.mp ht_mem, isEpsStationary_iff.mpr
      ⟨hint tBest, ((le_inv_mul_iff₀ (Nat.cast_pos.mpr hT_pos)).mpr hmin_le).trans havg⟩⟩,
    isEpsStationary_iff.mpr ⟨hgProd_int, ?_⟩⟩
  rw [integral_prod_symm _ hgProd_int]; dsimp only [μT, gProd]
  rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun k ↦
      ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 k s).x)‖ ^ 2 ∂P)]
  exact havg

/-- General nonconvex convergence of `MARINA-P` (product step-size form, valid for `L=LA=LB=0`). -/
theorem thm_marinap_gen_a_mul {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {L fStar p ω_P θ LA LB γ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality LA LB f) (hRand : IsMarinaPRandomness P p c C)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P θ (C t)) (hγ₀ : 0 < γ)
    (hγ₁ : γ * (L + Real.sqrt ((LA ^ 2 * ω_P + LB ^ 2 * θ) * (1 / p - 1))) ≤ 1)
    (st0 : MarinaPState n d) :
    (∀ t, Integrable (fun s ↦ ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2) P ∧
      Integrable (fun s ↦ marinaPLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s)) P) ∧
    (∀ t, ∫ s, marinaPLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 (t + 1) s) ∂P ≤
      ∫ s, marinaPLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s) ∂P -
        (γ / 2) * ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P) ∧
    ∀ {T : ℕ}, 1 ≤ T →
      (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
          ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P) ≤
        2 * marinaPLyapunov f fStar γ p LA LB st0 / (γ * (T : ℝ)) ∧
      (∀ {ε : ℝ}, 2 * marinaPLyapunov f fStar γ p LA LB st0 / (γ * (T : ℝ)) ≤ ε →
        (∃ tBest < T, IsEpsStationary P (avgObj f) ε
          (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
        IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))))
          (avgObj f) ε (fun q ↦ (marinaPRun f γ c C st0 q.2.1 q.1).x)) := by
  obtain ⟨hp0, _⟩ := marinaPRun_p_bounds hRand
  have hint_all :
      ∀ t, Integrable (fun s ↦ ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2) P ∧
        Integrable (fun s ↦ marinaPLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s)) P :=
    fun t ↦
      let h := marinaPWeightedGap_integrable_and_grad γ (1 / (2 * p)) hSmooth hBound hF hRand
        hC st0 t
      ⟨h.2.1, by simpa only [marinaPLyapunov_eq_weightedGap] using h.2.2.1⟩
  have hdesc : ∀ t, ∫ s, marinaPLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 (t + 1) s) ∂P ≤
      ∫ s, marinaPLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s) ∂P -
        (γ / 2) * ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P := by
    intro t; simp_rw [marinaPLyapunov_eq_weightedGap]
    have hrew : 2 * (1 / (2 * p)) * (1 - p) * (LA ^ 2 * ω_P + LB ^ 2 * θ) =
        (LA ^ 2 * ω_P + LB ^ 2 * θ) * (1 / p - 1) := by field_simp [hp0.ne']
    have hstep := marinaPWeightedGap_one_step_le hn hSmooth hBound hF hRand hC (hCorr t) hγ₀
      (by positivity) (hrew.symm ▸ hγ₁) st0
    rw [(marinaPWeightedGap_integrable_and_grad γ (1 / (2 * p)) hSmooth hBound hF hRand hC st0
      t).2.2.2]
    rw [show 1 / 2 + 1 / (2 * p) * (1 - p) = 1 / (2 * p) by field_simp [hp0.ne']; ring] at hstep
    exact hstep.trans_eq (by ring)
  refine ⟨hint_all, hdesc, fun {T} hT ↦ ?_⟩
  have hT_real : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos hT)
  let ΨExp : ℕ → ℝ := fun k ↦ ∫ s, marinaPLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 k s) ∂P
  have hsum_le : (γ / 2) * ∑ t ∈ Finset.range T,
      ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P ≤
      marinaPLyapunov f fStar γ p LA LB st0 := by
    rw [Finset.mul_sum]; have htel := Finset.sum_range_sub' ΨExp T
    have hΨ0 : ΨExp 0 = marinaPLyapunov f fStar γ p LA LB st0 := by
      dsimp only [ΨExp]; simp [marinaPRun_zero]
    have hΨT_nn : 0 ≤ ΨExp T :=
      integral_nonneg fun s ↦ marinaPLyapunov_nonneg hBound hγ₀.le hp0.le _
    linarith [Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ (by
      dsimp only [ΨExp]; linarith [hdesc t] : (γ / 2) *
        ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P ≤
          ΨExp t - ΨExp (t + 1))]
  have havg : (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
      ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P) ≤
      2 * marinaPLyapunov f fStar γ p LA LB st0 / (γ * (T : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hγ₀ hT_real)]
    linarith [(by field_simp [hT_real.ne'] : (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
      ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P) * (γ * (T : ℝ)) =
        2 * ((γ / 2) * ∑ t ∈ Finset.range T,
          ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P))]
  exact ⟨havg, fun hε ↦
    thm_marinap_gen_a_stationarity hF hRand hC st0 hT (fun t ↦ (hint_all t).1) (havg.trans hε)⟩

/-- Theorem D.1: general nonconvex convergence of `MARINA-P` for
`0 < γ ≤ 1 / (L + √((LA^2 * ω_P + LB^2 * θ) * (1 / p - 1)))`. -/
theorem thm_marinap_gen_a {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {L fStar p ω_P θ LA LB γ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality LA LB f) (hRand : IsMarinaPRandomness P p c C)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P θ (C t))
    (hden : 0 < L + Real.sqrt ((LA ^ 2 * ω_P + LB ^ 2 * θ) * (1 / p - 1))) (hγ₀ : 0 < γ)
    (hγ₁ : γ ≤ 1 / (L + Real.sqrt ((LA ^ 2 * ω_P + LB ^ 2 * θ) * (1 / p - 1))))
    (st0 : MarinaPState n d) :
    (∀ t, Integrable (fun s ↦ ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2) P ∧
      Integrable (fun s ↦ marinaPLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s)) P) ∧
    (∀ t, ∫ s, marinaPLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 (t + 1) s) ∂P ≤
      ∫ s, marinaPLyapunov f fStar γ p LA LB (marinaPRun f γ c C st0 t s) ∂P -
        (γ / 2) * ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P) ∧
    ∀ {T : ℕ}, 1 ≤ T →
      (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T,
          ∫ s, ‖gradient (avgObj f) ((marinaPRun f γ c C st0 t s).x)‖ ^ 2 ∂P) ≤
        2 * marinaPLyapunov f fStar γ p LA LB st0 / (γ * (T : ℝ)) ∧
      (∀ {ε : ℝ}, 2 * marinaPLyapunov f fStar γ p LA LB st0 / (γ * (T : ℝ)) ≤ ε →
        (∃ tBest < T, IsEpsStationary P (avgObj f) ε
          (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
        IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))))
          (avgObj f) ε (fun q ↦ (marinaPRun f γ c C st0 q.2.1 q.1).x)) :=
  thm_marinap_gen_a_mul hn hSmooth hBound hF hRand hC hCorr hγ₀ ((le_div_iff₀ hden).mp hγ₁) st0

/-! ### 3. Independent, general unbiased, correlated, and concrete 3-compressor theorems -/

private lemma marinaP_ceil_rate_bounds {B δ0 ε : ℝ} (hB : 0 < B) (hδ : 0 ≤ δ0) (hε : 0 < ε) :
    let T : ℕ := max 1 ⌈2 * δ0 * B / ε⌉₊
    1 ≤ T ∧ 2 * δ0 / (B⁻¹ * (T : ℝ)) ≤ ε ∧ (T : ℝ) ≤ 2 * δ0 * B / ε + 1 := by
  intro T
  have hT1 : 1 ≤ T := le_max_left 1 _
  have hceil : 2 * δ0 * B / ε ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈2 * δ0 * B / ε⌉₊)
  have hrate : 2 * δ0 / (B⁻¹ * (T : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (mul_pos (inv_pos.mpr hB) (by exact_mod_cast lt_of_lt_of_le Nat.one_pos hT1))]
    linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hceil) (inv_nonneg.mpr hB.le),
      (by field_simp [hB.ne'] : B⁻¹ * (2 * δ0 * B) = 2 * δ0),
      (by ring : B⁻¹ * ((T : ℝ) * ε) = B⁻¹ * (T : ℝ) * ε)]
  refine ⟨hT1, hrate, ?_⟩
  rw [show (T : ℝ) = max (1 : ℝ) (⌈2 * δ0 * B / ε⌉₊ : ℝ) by simp [T]]
  exact max_le (le_add_of_nonneg_left (by positivity)) (Nat.ceil_lt_add_one (by positivity)).le

private lemma thm_marinap_gen_of_theta {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {L fStar p ω_P θ θ' LA LB ε : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality LA LB f) (hRand : IsMarinaPRandomness P p c C)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P θ (C t)) (hθ : θ ≤ θ') (hε : 0 < ε)
    (st0 : MarinaPState n d) (hw0 : ∀ i, st0.w i = st0.x)
    (hden : 0 < L + Real.sqrt ((LA ^ 2 * ω_P + LB ^ 2 * θ') * (1 / p))) :
    let γ : ℝ := (L + Real.sqrt ((LA ^ 2 * ω_P + LB ^ 2 * θ') * (1 / p)))⁻¹
    let T : ℕ := max 1 ⌈2 * initGap (avgObj f) fStar st0.x *
      (L + Real.sqrt ((LA ^ 2 * ω_P + LB ^ 2 * θ') * (1 / p))) / ε⌉₊
    1 ≤ T ∧ (T : ℝ) ≤ 2 * initGap (avgObj f) fStar st0.x *
        (L + Real.sqrt ((LA ^ 2 * ω_P + LB ^ 2 * θ') * (1 / p))) / ε + 1 ∧
      (∃ tBest < T, IsEpsStationary P (avgObj f) ε
        (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
      IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))))
        (avgObj f) ε (fun q ↦ (marinaPRun f γ c C st0 q.2.1 q.1).x) := by
  intro γ T; obtain ⟨hp0, hp1⟩ := marinaPRun_p_bounds hRand
  have h1p_nn : 0 ≤ 1 / p - 1 := by
    rw [one_div, le_sub_iff_add_le, zero_add]; exact (one_le_inv₀ hp0).mpr hp1
  have hcoeff_nn : 0 ≤ LA ^ 2 * ω_P + LB ^ 2 * θ := add_nonneg
    (mul_nonneg (sq_nonneg _) (hC 0 ⟨0, hn⟩).nonneg) (mul_nonneg (sq_nonneg _) (hCorr 0).nonneg)
  have hcoeff_le : LA ^ 2 * ω_P + LB ^ 2 * θ ≤ LA ^ 2 * ω_P + LB ^ 2 * θ' :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hθ (sq_nonneg LB))
  have hγ_mul : γ * (L + Real.sqrt ((LA ^ 2 * ω_P + LB ^ 2 * θ) * (1 / p - 1))) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.sqrt_le_sqrt
      (mul_le_mul hcoeff_le (sub_le_self _ zero_le_one) h1p_nn (hcoeff_nn.trans hcoeff_le))))
      (inv_pos.mpr hden).le).trans_eq (inv_mul_cancel₀ hden.ne')
  obtain ⟨hT1, hrate, hT_upper⟩ := marinaP_ceil_rate_bounds hden (hBound.initGap_nonneg st0.x) hε
  have hgen := (thm_marinap_gen_a_mul hn hSmooth hBound hF hRand hC hCorr (inv_pos.mpr hden)
    hγ_mul st0).2.2 hT1
  rw [marinaPLyapunov_eq_initGap hn f fStar γ p LA LB hw0] at hgen
  exact ⟨hT1, hT_upper, hgen.2 hrate⟩

/-- Theorem D.8: convergence of `MARINA-P` for
independent compressors `C t i ∈ 𝕌(ω_P)` with `γ = (L + √((LA^2 + LB^2 / n) * (ω_P / p)))⁻¹`. -/
theorem thm_marinap_gen_indep_compressors {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {L fStar p ω_P LA LB ε : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality LA LB f) (hRand : IsMarinaPRandomness P p c C)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hIndep : ∀ t, AreIndependentCompressors P (C t))
    (hε : 0 < ε) (st0 : MarinaPState n d) (hw0 : ∀ i, st0.w i = st0.x)
    (hden : 0 < L + Real.sqrt ((LA ^ 2 + LB ^ 2 / (n : ℝ)) * (ω_P / p))) :
    let γ : ℝ := (L + Real.sqrt ((LA ^ 2 + LB ^ 2 / (n : ℝ)) * (ω_P / p)))⁻¹
    let T : ℕ := max 1 ⌈2 * initGap (avgObj f) fStar st0.x *
      (L + Real.sqrt ((LA ^ 2 + LB ^ 2 / (n : ℝ)) * (ω_P / p))) / ε⌉₊
    1 ≤ T ∧
      (T : ℝ) ≤ 2 * initGap (avgObj f) fStar st0.x *
        (L + Real.sqrt ((LA ^ 2 + LB ^ 2 / (n : ℝ)) * (ω_P / p))) / ε + 1 ∧
      (∃ tBest < T, IsEpsStationary P (avgObj f) ε
        (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
      IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))))
        (avgObj f) ε (fun q ↦ (marinaPRun f γ c C st0 q.2.1 q.1).x) := by
  have hrew : (LA ^ 2 * ω_P + LB ^ 2 * (ω_P / (n : ℝ))) * (1 / p) =
      (LA ^ 2 + LB ^ 2 / (n : ℝ)) * (ω_P / p) := by ring
  have hgen := thm_marinap_gen_of_theta hn hSmooth hBound hF hRand hC
    (fun t ↦ lemma_theta_indep hn (hC t) (hIndep t)) le_rfl hε st0 hw0 (hrew ▸ hden)
  rwa [hrew] at hgen

/-- Remark D.3(a): convergence of `MARINA-P` for general unbiased compressors `C t i ∈ 𝕌(ω_P)`
with `γ = (L + √((LA^2 + LB^2) * (ω_P / p)))⁻¹`. -/
theorem remark_marinap_gen_unbiased {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {L fStar p ω_P LA LB ε : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality LA LB f) (hRand : IsMarinaPRandomness P p c C)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hε : 0 < ε) (st0 : MarinaPState n d) (hw0 : ∀ i, st0.w i = st0.x)
    (hden : 0 < L + Real.sqrt ((LA ^ 2 + LB ^ 2) * (ω_P / p))) :
    let γ : ℝ := (L + Real.sqrt ((LA ^ 2 + LB ^ 2) * (ω_P / p)))⁻¹
    let T : ℕ := max 1 ⌈2 * initGap (avgObj f) fStar st0.x *
      (L + Real.sqrt ((LA ^ 2 + LB ^ 2) * (ω_P / p))) / ε⌉₊
    1 ≤ T ∧
      (T : ℝ) ≤ 2 * initGap (avgObj f) fStar st0.x *
        (L + Real.sqrt ((LA ^ 2 + LB ^ 2) * (ω_P / p))) / ε + 1 ∧
      (∃ tBest < T, IsEpsStationary P (avgObj f) ε
        (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
      IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))))
        (avgObj f) ε (fun q ↦ (marinaPRun f γ c C st0 q.2.1 q.1).x) := by
  have hrew : (LA ^ 2 * ω_P + LB ^ 2 * ω_P) * (1 / p) = (LA ^ 2 + LB ^ 2) * (ω_P / p) := by ring
  have hgen := thm_marinap_gen_of_theta hn hSmooth hBound hF hRand hC
    (fun t ↦ lemma_theta_same hn (hC t)) le_rfl hε st0 hw0 (hrew ▸ hden)
  rwa [hrew] at hgen

/-- Remark D.3(c) & Theorem 4.6 (general `ℙ(0)` class): convergence of `MARINA-P` for
`C t i ∈ 𝕌(ω_P) ∩ ℙ(0)` with `γ = (L + LA * √(ω_P * (1/p - 1)))⁻¹` or `(L + LA * √(ω_P/p))⁻¹`. -/
theorem remark_marinap_gen_correlated_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    {L fStar p ω_P LA LB ε : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality LA LB f) (hRand : IsMarinaPRandomness P p c C)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P 0 (C t))
    (hε : 0 < ε) (st0 : MarinaPState n d) (hw0 : ∀ i, st0.w i = st0.x)
    (hden₁ : 0 < L + LA * Real.sqrt (ω_P * (1 / p - 1)))
    (hden₂ : 0 < L + LA * Real.sqrt (ω_P / p)) :
    (let γ₁ : ℝ := (L + LA * Real.sqrt (ω_P * (1 / p - 1)))⁻¹
     let T₁ : ℕ := max 1 ⌈2 * initGap (avgObj f) fStar st0.x *
       (L + LA * Real.sqrt (ω_P * (1 / p - 1))) / ε⌉₊
     1 ≤ T₁ ∧
       (T₁ : ℝ) ≤ 2 * initGap (avgObj f) fStar st0.x *
         (L + LA * Real.sqrt (ω_P * (1 / p - 1))) / ε + 1 ∧
       (∃ tBest < T₁, IsEpsStationary P (avgObj f) ε
         (fun s ↦ (marinaPRun f γ₁ c C st0 tBest s).x)) ∧
       IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T₁))))
         (avgObj f) ε (fun q ↦ (marinaPRun f γ₁ c C st0 q.2.1 q.1).x)) ∧
    (let γ₂ : ℝ := (L + LA * Real.sqrt (ω_P / p))⁻¹
     let T₂ : ℕ := max 1 ⌈2 * initGap (avgObj f) fStar st0.x *
       (L + LA * Real.sqrt (ω_P / p)) / ε⌉₊
     1 ≤ T₂ ∧
       (T₂ : ℝ) ≤ 2 * initGap (avgObj f) fStar st0.x *
         (L + LA * Real.sqrt (ω_P / p)) / ε + 1 ∧
       (∃ tBest < T₂, IsEpsStationary P (avgObj f) ε
         (fun s ↦ (marinaPRun f γ₂ c C st0 tBest s).x)) ∧
       IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T₂))))
         (avgObj f) ε (fun q ↦ (marinaPRun f γ₂ c C st0 q.2.1 q.1).x)) := by
  have hsqrt2 : Real.sqrt ((LA ^ 2 * ω_P + LB ^ 2 * 0) * (1 / p)) = LA * Real.sqrt (ω_P / p) := by
    rw [mul_zero, add_zero, mul_assoc, Real.sqrt_mul (sq_nonneg LA), Real.sqrt_sq hF.nonneg_left,
      mul_one_div]
  refine ⟨?_, ?_⟩
  · dsimp only; set γ₁ : ℝ := (L + LA * Real.sqrt (ω_P * (1 / p - 1)))⁻¹
    have hγ₁_mul : γ₁ * (L + Real.sqrt ((LA ^ 2 * ω_P + LB ^ 2 * 0) * (1 / p - 1))) ≤ 1 := by
      rw [mul_zero, add_zero, mul_assoc, Real.sqrt_mul (sq_nonneg LA), Real.sqrt_sq hF.nonneg_left]
      exact (inv_mul_cancel₀ hden₁.ne').le
    obtain ⟨hT1, hrate, hT_upper⟩ := marinaP_ceil_rate_bounds hden₁ (hBound.initGap_nonneg st0.x) hε
    have hgen := (thm_marinap_gen_a_mul hn hSmooth hBound hF hRand hC hCorr
      (inv_pos.mpr hden₁) hγ₁_mul st0).2.2 hT1
    rw [marinaPLyapunov_eq_initGap hn f fStar γ₁ p LA LB hw0] at hgen
    exact ⟨hT1, hT_upper, hgen.2 hrate⟩
  · have hgen := thm_marinap_gen_of_theta hn hSmooth hBound hF hRand hC hCorr le_rfl hε st0 hw0
      (hsqrt2 ▸ hden₂)
    rwa [hsqrt2] at hgen

/-- Infinite-product probability space realizing `PermK` (`d = q * n`, `ω_P = n - 1`, `θ = 0`)
with `q`-sparsity and exact worker-average restoration. -/
theorem permK_probSpace_exists {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
      IsMarinaPRandomness P p c C ∧ (∀ t i, IsUnbiasedCompressor P ((n : ℝ) - 1) (C t i)) ∧
      (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
      (∀ t i, IsSparseCompressor q (C t i)) ∧
      (∀ t s, HasExactAvg (fun i ↦ C t i s)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin d)) := instMeasurableSpacePerm (Fin d)
  obtain ⟨hUnb0, hCorr0⟩ := permK_mem_U_and_P hn hq hd
  obtain ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, hCorr, _, hSparse, _, hAvg⟩ :=
    exists_marinaP_probSpace_full (permKMeasure d) hp0 hp1
      (fun i ↦ measurable_uncurry_permK hd i) hUnb0 hCorr0
  exact ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, hCorr,
    hSparse q (fun i ↦ permK_isSparseCompressor hd i),
    fun t s ↦ hasExactAvg_iff.mpr (hAvg (permK_avgVec hn hd) t s)⟩

/-- Theorem D.2: concrete infinite-product realizations for
`MARINA-P` using (a) `SameRandK`, (b) independent `RandK`, and (c) `PermK` (`d = q * n`). -/
theorem thm_marinap_gen_3comp {n q d K : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    (hK1 : 1 ≤ K) (hKd : K ≤ d) {L fStar p LA LB ε : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality LA LB f) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (st0 : MarinaPState n d) (hw0 : ∀ i, st0.w i = st0.x)
    (hdenA : 0 < L + Real.sqrt ((LA ^ 2 + LB ^ 2) * (((d : ℝ) / (K : ℝ) - 1) / p)))
    (hdenB : 0 < L + Real.sqrt ((LA ^ 2 + LB ^ 2 / (n : ℝ)) * (((d : ℝ) / (K : ℝ) - 1) / p)))
    (hdenC : 0 < L + LA * Real.sqrt (((n : ℝ) - 1) / p)) :
    (let ω_P := (d : ℝ) / (K : ℝ) - 1
     let γ := (L + Real.sqrt ((LA ^ 2 + LB ^ 2) * (ω_P / p)))⁻¹
     let T := max 1 ⌈2 * initGap (avgObj f) fStar st0.x *
       (L + Real.sqrt ((LA ^ 2 + LB ^ 2) * (ω_P / p))) / ε⌉₊
     ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
       (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
       IsMarinaPRandomness P p c C ∧ (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
       (∀ t, IsCorrelatedCompressorFamily P ω_P (C t)) ∧
       (∀ t i, IsSparseCompressor K (C t i)) ∧ (∀ t i j, C t i = C t j) ∧ 1 ≤ T ∧
       (T : ℝ) ≤ 2 * initGap (avgObj f) fStar st0.x *
         (L + Real.sqrt ((LA ^ 2 + LB ^ 2) * (ω_P / p))) / ε + 1 ∧
       (∃ tBest < T, IsEpsStationary P (avgObj f) ε
         (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
       IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))))
         (avgObj f) ε (fun q ↦ (marinaPRun f γ c C st0 q.2.1 q.1).x)) ∧
    (let ω_P := (d : ℝ) / (K : ℝ) - 1
     let γ := (L + Real.sqrt ((LA ^ 2 + LB ^ 2 / (n : ℝ)) * (ω_P / p)))⁻¹
     let T := max 1 ⌈2 * initGap (avgObj f) fStar st0.x *
       (L + Real.sqrt ((LA ^ 2 + LB ^ 2 / (n : ℝ)) * (ω_P / p))) / ε⌉₊
     ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
       (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
       IsMarinaPRandomness P p c C ∧ (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
       (∀ t, AreIndependentCompressors P (C t)) ∧
       (∀ t i, IsSparseCompressor K (C t i)) ∧ 1 ≤ T ∧
       (T : ℝ) ≤ 2 * initGap (avgObj f) fStar st0.x *
         (L + Real.sqrt ((LA ^ 2 + LB ^ 2 / (n : ℝ)) * (ω_P / p))) / ε + 1 ∧
       (∃ tBest < T, IsEpsStationary P (avgObj f) ε
         (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
       IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))))
         (avgObj f) ε (fun q ↦ (marinaPRun f γ c C st0 q.2.1 q.1).x)) ∧
    (let ω_P := (n : ℝ) - 1
     let γ := (L + LA * Real.sqrt (ω_P / p))⁻¹
     let T := max 1 ⌈2 * initGap (avgObj f) fStar st0.x * (L + LA * Real.sqrt (ω_P / p)) / ε⌉₊
     ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
       (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
       IsMarinaPRandomness P p c C ∧ (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
       (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
       (∀ t i, IsSparseCompressor q (C t i)) ∧
       (∀ t s, HasExactAvg (fun i ↦ C t i s)) ∧ 1 ≤ T ∧
       (T : ℝ) ≤ 2 * initGap (avgObj f) fStar st0.x * (L + LA * Real.sqrt (ω_P / p)) / ε + 1 ∧
       (∃ tBest < T, IsEpsStationary P (avgObj f) ε
         (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
       IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))))
         (avgObj f) ε (fun q ↦ (marinaPRun f γ c C st0 q.2.1 q.1).x)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hUnb0, hCorr0⟩ := sameRandKSub_mem_U_and_P (n := n) hn hK1 hKd
    obtain ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, hCorr, _, hSp, hEq, _⟩ :=
      exists_marinaP_probSpace_full (randKSubMeasure hKd) hp0 hp1
        (fun i ↦ measurable_uncurry_sameRandKSub K i) hUnb0 hCorr0
    have h := remark_marinap_gen_unbiased hn hSmooth hBound hF hRand hUnb hε st0 hw0 hdenA
    exact ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, hCorr,
      hSp K (fun i ↦ sameRandKSub_isSparseCompressor i), hEq (fun _ _ ↦ by ext _ _; simp),
      h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · obtain ⟨hInd0, hUnb0, hCorr0⟩ := indepRandKSub_mem_U_and_P (n := n) hn hK1 hKd
    obtain ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, _, hInd, hSp, _, _⟩ :=
      exists_marinaP_probSpace_full (indepRandKSubMeasure n hKd) hp0 hp1
        (fun i ↦ measurable_uncurry_indepRandKSub K i) hUnb0 hCorr0
    have h := thm_marinap_gen_indep_compressors hn hSmooth hBound hF hRand hUnb (hInd hInd0)
      hε st0 hw0 hdenB
    exact ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, hInd hInd0,
      hSp K (fun i ↦ indepRandKSub_isSparseCompressor i), h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · obtain ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, hCorr, hSp, hAvg⟩ :=
      permK_probSpace_exists hn hq hd hp0 hp1
    have hsqrt2 : Real.sqrt ((LA ^ 2 * ((n : ℝ) - 1) + LB ^ 2 * 0) * (1 / p)) =
        LA * Real.sqrt (((n : ℝ) - 1) / p) := by rw [mul_zero, add_zero, mul_assoc,
      Real.sqrt_mul (sq_nonneg LA), Real.sqrt_sq hF.nonneg_left, mul_one_div]
    have h := thm_marinap_gen_of_theta hn hSmooth hBound hF hRand hUnb hCorr le_rfl hε st0 hw0
      (hsqrt2 ▸ hdenC)
    rw [hsqrt2] at h
    exact ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, hCorr, hSp, hAvg, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Theorem 4.6: convergence of `MARINA-P` with `PermK` (`d = q * n`,
`ω_P = n - 1`) and tight step size `γ = (L + LA * √(ω_P * (1 / p - 1)))⁻¹`. -/
theorem thm_marinap_gen {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {L fStar p LA LB ε : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality LA LB f) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (st0 : MarinaPState n d) (hw0 : ∀ i, st0.w i = st0.x)
    (hden : 0 < L + LA * Real.sqrt (((n : ℝ) - 1) * (1 / p - 1))) :
    let ω_P : ℝ := (n : ℝ) - 1
    let γ : ℝ := (L + LA * Real.sqrt (ω_P * (1 / p - 1)))⁻¹
    let T : ℕ := max 1 ⌈2 * initGap (avgObj f) fStar st0.x *
      (L + LA * Real.sqrt (ω_P * (1 / p - 1))) / ε⌉₊
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
      IsMarinaPRandomness P p c C ∧ (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
      (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
      (∀ t i, IsSparseCompressor q (C t i)) ∧
      (∀ t s, HasExactAvg (fun i ↦ C t i s)) ∧ 1 ≤ T ∧
      (T : ℝ) ≤ 2 * initGap (avgObj f) fStar st0.x * (L + LA * Real.sqrt (ω_P / p)) / ε + 1 ∧
      (∃ tBest < T, IsEpsStationary P (avgObj f) ε
        (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
      IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))))
        (avgObj f) ε (fun q ↦ (marinaPRun f γ c C st0 q.2.1 q.1).x) := by
  obtain ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, hCorr, hSp, hAvg⟩ :=
    permK_probSpace_exists hn hq hd hp0 hp1
  have hle_b : L + LA * Real.sqrt (((n : ℝ) - 1) * (1 / p - 1)) ≤
      L + LA * Real.sqrt (((n : ℝ) - 1) / p) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
      rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left (by simp [one_div])
        (sub_nonneg.mpr (by exact_mod_cast hn)))) hF.nonneg_left)
  obtain ⟨h1, _⟩ := remark_marinap_gen_correlated_zero hn hSmooth hBound hF hRand hUnb hCorr
    hε st0 hw0 hden (hden.trans_le hle_b)
  exact ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, hCorr, hSp, hAvg, h1.1, h1.2.1.trans (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle_b (mul_nonneg zero_le_two
      (hBound.initGap_nonneg st0.x))) hε.le) le_rfl), h1.2.2.1, h1.2.2.2⟩

/-! ### 4. Communication complexity corollaries and quadratic specializations -/

private lemma s2w_commCost_lin_bound {n q d : ℕ} (hn : 0 < n) (hd : d = q * n)
    {δ0 L S B ε : ℝ} (hδ0 : 0 ≤ δ0) (hε : 0 < ε) (hBB' : B ≤ L + (n : ℝ) * S)
    {T : ℕ} (hT : (T : ℝ) ≤ 2 * δ0 * B / ε + 1) :
    commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T ≤
      4 * ((d : ℝ) * δ0 * L / ((n : ℝ) * ε) + (d : ℝ) * δ0 * S / ε) + 2 * (d : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_le : (q : ℝ) ≤ (d : ℝ) / (n : ℝ) := by
    rw [(by exact_mod_cast hd : (d : ℝ) = (q : ℝ) * (n : ℝ)), mul_div_cancel_right₀ _ hn_pos.ne']
  have hT' : (T : ℝ) ≤ 2 * δ0 * (L + (n : ℝ) * S) / ε + 1 := by
    linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBB'
      (by positivity : 0 ≤ 2 * δ0)) hε.le]
  rw [commCost_apply]
  refine ((mul_le_mul_of_nonneg_right (bernoulliSparsifierCoords_le_two_mul_div hn rfl hq_le)
    (Nat.cast_nonneg T)).trans (mul_le_mul_of_nonneg_left hT' (by positivity))).trans_eq ?_
  field_simp [hn_pos.ne', hε.ne']; ring

private lemma permK_rate_term_simp {n : ℕ} (hn : 0 < n) {LA : ℝ} (hLA : 0 ≤ LA) :
    LA * Real.sqrt (((n : ℝ) - 1) / (1 / (n : ℝ))) ≤ (n : ℝ) * LA := by
  have hn1 : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn); rw [one_div, div_inv_eq_mul]
  exact (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq
    (Real.sqrt_sq (Nat.cast_nonneg n))) hLA).trans_eq (mul_comm LA (n : ℝ))

private lemma randK_rate_term_simp {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {C : ℝ} (hC : 0 ≤ C) :
    Real.sqrt (C * (((d : ℝ) / (q : ℝ) - 1) / (1 / (n : ℝ)))) ≤ (n : ℝ) * Real.sqrt C := by
  rw [(by rw [(by exact_mod_cast hd : (d : ℝ) = (q : ℝ) * (n : ℝ)),
      mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hq).ne'] : (d : ℝ) / (q : ℝ) = (n : ℝ)),
    one_div, div_inv_eq_mul]
  have hn1 : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (by nlinarith : ((n : ℝ) - 1) * (n : ℝ) ≤ (n : ℝ) ^ 2) hC)).trans_eq
    (by rw [Real.sqrt_mul hC _, Real.sqrt_sq (Nat.cast_nonneg n), mul_comm])

/-- Corollary D.4: `s2w` communication complexity of `MARINA-P`
with `p = 1 / n`, `K = q = d / n` (`d = q * n`) for `SameRandK`, `IndepRandK`, and `PermK`. -/
theorem cor_main_corollary_3comp {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {L fStar LA LB ε : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality LA LB f) (hε : 0 < ε)
    (st0 : MarinaPState n d) (hw0 : ∀ i, st0.w i = st0.x)
    (hdenA : 0 < L + Real.sqrt ((LA ^ 2 + LB ^ 2) * (((d : ℝ) / (q : ℝ) - 1) / (1 / (n : ℝ)))))
    (hdenB : 0 < L +
      Real.sqrt ((LA ^ 2 + LB ^ 2 / (n : ℝ)) * (((d : ℝ) / (q : ℝ) - 1) / (1 / (n : ℝ)))))
    (hdenC : 0 < L + LA * Real.sqrt (((n : ℝ) - 1) / (1 / (n : ℝ)))) :
    let p : ℝ := 1 / (n : ℝ)
    let δ0 : ℝ := initGap (avgObj f) fStar st0.x
    (let ω_P := (d : ℝ) / (q : ℝ) - 1
     let γ := (L + Real.sqrt ((LA ^ 2 + LB ^ 2) * (ω_P / p)))⁻¹
     let T := max 1 ⌈2 * δ0 * (L + Real.sqrt ((LA ^ 2 + LB ^ 2) * (ω_P / p))) / ε⌉₊
     ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
       (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
       IsMarinaPRandomness P p c C ∧ (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
       (∀ t, IsCorrelatedCompressorFamily P ω_P (C t)) ∧
       (∀ t i, IsSparseCompressor q (C t i)) ∧ (∀ t i j, C t i = C t j) ∧
       (∃ tBest < T, IsEpsStationary P (avgObj f) ε
         (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
       (∀ i : Fin n, Integrable (fun s ↦ (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ)) P ∧
         ∫ s, (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ) ∂P ≤
           commCost (bernoulliSparsifierCoords p d q) T) ∧
       commCost (bernoulliSparsifierCoords p d q) T ≤
         4 * ((d : ℝ) * δ0 * L / ((n : ℝ) * ε) +
           (d : ℝ) * δ0 * Real.sqrt (LA ^ 2 + LB ^ 2) / ε) + 2 * (d : ℝ) / (n : ℝ)) ∧
    (let ω_P := (d : ℝ) / (q : ℝ) - 1
     let γ := (L + Real.sqrt ((LA ^ 2 + LB ^ 2 / (n : ℝ)) * (ω_P / p)))⁻¹
     let T := max 1 ⌈2 * δ0 * (L + Real.sqrt ((LA ^ 2 + LB ^ 2 / (n : ℝ)) * (ω_P / p))) / ε⌉₊
     ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
       (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
       IsMarinaPRandomness P p c C ∧ (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
       (∀ t, AreIndependentCompressors P (C t)) ∧
       (∀ t i, IsSparseCompressor q (C t i)) ∧
       (∃ tBest < T, IsEpsStationary P (avgObj f) ε
         (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
       (∀ i : Fin n, Integrable (fun s ↦ (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ)) P ∧
         ∫ s, (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ) ∂P ≤
           commCost (bernoulliSparsifierCoords p d q) T) ∧
       commCost (bernoulliSparsifierCoords p d q) T ≤
         4 * ((d : ℝ) * δ0 * L / ((n : ℝ) * ε) +
           (d : ℝ) * δ0 * Real.sqrt (LA ^ 2 + LB ^ 2 / (n : ℝ)) / ε) + 2 * (d : ℝ) / (n : ℝ)) ∧
    (let ω_P := (n : ℝ) - 1
     let γ := (L + LA * Real.sqrt (ω_P / p))⁻¹
     let T := max 1 ⌈2 * δ0 * (L + LA * Real.sqrt (ω_P / p)) / ε⌉₊
     ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
       (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
       IsMarinaPRandomness P p c C ∧ (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
       (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
       (∀ t i, IsSparseCompressor q (C t i)) ∧ (∀ t s, HasExactAvg (fun i ↦ C t i s)) ∧
       (∃ tBest < T, IsEpsStationary P (avgObj f) ε
         (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
       (∀ i : Fin n, Integrable (fun s ↦ (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ)) P ∧
         ∫ s, (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ) ∂P ≤
           commCost (bernoulliSparsifierCoords p d q) T) ∧
       commCost (bernoulliSparsifierCoords p d q) T ≤
         4 * ((d : ℝ) * δ0 * L / ((n : ℝ) * ε) + (d : ℝ) * δ0 * LA / ε) +
           2 * (d : ℝ) / (n : ℝ)) := by
  have hp0 : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hp1 : (1 / (n : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n)
  obtain ⟨⟨ΩA, mA, PA, hPA, cA, CA, hRA, hUA, hCA, hSpA, hEqA, _, hTuA, hDetA, _⟩,
    ⟨ΩB, mB, PB, hPB, cB, CB, hRB, hUB, hIB, hSpB, _, hTuB, hDetB, _⟩,
    ⟨ΩC, mC, PC, hPC, cC, CC, hRC, hUC, hCC, hSpC, hAvgC, _, hTuC, hDetC, _⟩⟩ :=
    thm_marinap_gen_3comp hn hq hd hq (hd ▸ Nat.le_mul_of_pos_right q hn)
      hSmooth hBound hF hp0 hp1 hε st0 hw0 hdenA hdenB hdenC
  have hδ0 := hBound.initGap_nonneg st0.x
  exact ⟨⟨ΩA, mA, PA, hPA, cA, CA, hRA, hUA, hCA, hSpA, hEqA, hDetA,
      fun i ↦ integral_marinaPS2WTotalCoords_le hRA hSpA st0 _ i,
      s2w_commCost_lin_bound hn hd hδ0 hε
        (add_le_add le_rfl (randK_rate_term_simp hn hq hd (by positivity))) hTuA⟩,
    ⟨ΩB, mB, PB, hPB, cB, CB, hRB, hUB, hIB, hSpB, hDetB,
      fun i ↦ integral_marinaPS2WTotalCoords_le hRB hSpB st0 _ i,
      s2w_commCost_lin_bound hn hd hδ0 hε
        (add_le_add le_rfl (randK_rate_term_simp hn hq hd (by positivity))) hTuB⟩,
    ⟨ΩC, mC, PC, hPC, cC, CC, hRC, hUC, hCC, hSpC, hAvgC, hDetC,
      fun i ↦ integral_marinaPS2WTotalCoords_le hRC hSpC st0 _ i,
      s2w_commCost_lin_bound hn hd hδ0 hε
        (add_le_add le_rfl (permK_rate_term_simp hn hF.nonneg_left)) hTuC⟩⟩

/-- Corollary 4.7: `s2w` communication complexity of `MARINA-P` with
`PermK` (`d = q * n`, `p = 1 / n`) and tight Theorem 4.6 step size. -/
theorem cor_main_corollary {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {L fStar LA LB ε : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality LA LB f) (hε : 0 < ε)
    (st0 : MarinaPState n d) (hw0 : ∀ i, st0.w i = st0.x)
    (hden : 0 < L + LA * Real.sqrt (((n : ℝ) - 1) * (1 / (1 / (n : ℝ)) - 1))) :
    let p : ℝ := 1 / (n : ℝ)
    let ω_P : ℝ := (n : ℝ) - 1
    let δ0 : ℝ := initGap (avgObj f) fStar st0.x
    let γ : ℝ := (L + LA * Real.sqrt (ω_P * (1 / p - 1)))⁻¹
    let T : ℕ := max 1 ⌈2 * δ0 * (L + LA * Real.sqrt (ω_P * (1 / p - 1))) / ε⌉₊
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
      IsMarinaPRandomness P p c C ∧
      (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
      (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
      (∀ t i, IsSparseCompressor q (C t i)) ∧ (∀ t s, HasExactAvg (fun i ↦ C t i s)) ∧
      (∃ tBest < T, IsEpsStationary P (avgObj f) ε
        (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
      (∀ i : Fin n,
        Integrable (fun s ↦ (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ)) P ∧
          ∫ s, (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ) ∂P ≤
            commCost (bernoulliSparsifierCoords p d q) T) ∧
      commCost (bernoulliSparsifierCoords p d q) T ≤
        4 * ((d : ℝ) * δ0 * L / ((n : ℝ) * ε) + (d : ℝ) * δ0 * LA / ε) +
          2 * (d : ℝ) / (n : ℝ) := by
  obtain ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, hCorr, hSp, hAvg, _, hTu, hDet, _⟩ :=
    thm_marinap_gen hn hq hd hSmooth hBound hF (one_div_pos.mpr (Nat.cast_pos.mpr hn))
      (div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n)) hε st0 hw0 hden
  exact ⟨Ω, mΩ, P, hP, c, C, hRand, hUnb, hCorr, hSp, hAvg, hDet,
    fun i ↦ integral_marinaPS2WTotalCoords_le hRand hSp st0 _ i,
    s2w_commCost_lin_bound hn hd (hBound.initGap_nonneg st0.x) hε
      (add_le_add le_rfl (permK_rate_term_simp hn hF.nonneg_left)) hTu⟩

/-- Remark D.5: for `LA = 0`, `s2w` complexities reduce to `O(δ0 d (L/n + LB)/ε)` (`SameRandK`),
`O(δ0 d (L/n + LB/√n)/ε)` (`RandK`), and `O(δ0 d L / (n ε))` (`PermK`). -/
theorem remark_comm_complexity_la_zero {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {L fStar LB ε : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hF : FunctionalInequality 0 LB f) (hε : 0 < ε)
    (st0 : MarinaPState n d) (hw0 : ∀ i, st0.w i = st0.x) (hL_pos : 0 < L) :
    let p : ℝ := 1 / (n : ℝ)
    let δ0 : ℝ := initGap (avgObj f) fStar st0.x
    (let ω_P := (d : ℝ) / (q : ℝ) - 1
     let γ := (L + Real.sqrt ((0 ^ 2 + LB ^ 2) * (ω_P / p)))⁻¹
     let T := max 1 ⌈2 * δ0 * (L + Real.sqrt ((0 ^ 2 + LB ^ 2) * (ω_P / p))) / ε⌉₊
     ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
       (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d), IsMarinaPRandomness P p c C ∧
       (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
       (∀ t, IsCorrelatedCompressorFamily P ω_P (C t)) ∧
       (∀ t i, IsSparseCompressor q (C t i)) ∧ (∀ t i j, C t i = C t j) ∧
       (∃ tBest < T, IsEpsStationary P (avgObj f) ε
         (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
       (∀ i : Fin n, Integrable
           (fun s ↦ (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ)) P ∧
         ∫ s, (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ) ∂P ≤
           commCost (bernoulliSparsifierCoords p d q) T) ∧
       commCost (bernoulliSparsifierCoords p d q) T ≤
         4 * ((d : ℝ) * δ0 * (L / (n : ℝ) + LB) / ε) + 2 * (d : ℝ) / (n : ℝ)) ∧
    (let ω_P := (d : ℝ) / (q : ℝ) - 1
     let γ := (L + Real.sqrt ((0 ^ 2 + LB ^ 2 / (n : ℝ)) * (ω_P / p)))⁻¹
     let T := max 1 ⌈2 * δ0 * (L + Real.sqrt ((0 ^ 2 + LB ^ 2 / (n : ℝ)) * (ω_P / p))) / ε⌉₊
     ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
       (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d), IsMarinaPRandomness P p c C ∧
       (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
       (∀ t, AreIndependentCompressors P (C t)) ∧
       (∀ t i, IsSparseCompressor q (C t i)) ∧
       (∃ tBest < T, IsEpsStationary P (avgObj f) ε
         (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
       (∀ i : Fin n, Integrable
           (fun s ↦ (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ)) P ∧
         ∫ s, (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ) ∂P ≤
           commCost (bernoulliSparsifierCoords p d q) T) ∧
       commCost (bernoulliSparsifierCoords p d q) T ≤
         4 * ((d : ℝ) * δ0 * (L / (n : ℝ) + LB / Real.sqrt (n : ℝ)) / ε) +
           2 * (d : ℝ) / (n : ℝ)) ∧
    (let ω_P := (n : ℝ) - 1
     let γ := (L + 0 * Real.sqrt (ω_P / p))⁻¹
     let T := max 1 ⌈2 * δ0 * (L + 0 * Real.sqrt (ω_P / p)) / ε⌉₊
     ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
       (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d), IsMarinaPRandomness P p c C ∧
       (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
       (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
       (∀ t i, IsSparseCompressor q (C t i)) ∧ (∀ t s, HasExactAvg (fun i ↦ C t i s)) ∧
       (∃ tBest < T, IsEpsStationary P (avgObj f) ε
         (fun s ↦ (marinaPRun f γ c C st0 tBest s).x)) ∧
       (∀ i : Fin n, Integrable
           (fun s ↦ (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ)) P ∧
         ∫ s, (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ) ∂P ≤
           commCost (bernoulliSparsifierCoords p d q) T) ∧
       commCost (bernoulliSparsifierCoords p d q) T ≤
         4 * ((d : ℝ) * δ0 * L / ((n : ℝ) * ε)) + 2 * (d : ℝ) / (n : ℝ)) := by
  obtain ⟨⟨ΩA, mA, PA, hPA, cA, CA, hRA, hUA, hCA, hSpA, hEqA, hDetA, hCoordsA, hCostA⟩,
    ⟨ΩB, mB, PB, hPB, cB, CB, hRB, hUB, hIB, hSpB, hDetB, hCoordsB, hCostB⟩,
    ⟨ΩC, mC, PC, hPC, cC, CC, hRC, hUC, hCC, hSpC, hAvgC, hDetC, hCoordsC, hCostC⟩⟩ :=
    cor_main_corollary_3comp hn hq hd hSmooth hBound hF hε st0 hw0 (add_pos_of_pos_of_nonneg
      hL_pos (Real.sqrt_nonneg _)) (add_pos_of_pos_of_nonneg hL_pos (Real.sqrt_nonneg _))
      (by simpa using hL_pos)
  have hLB := hF.nonneg_right; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show Real.sqrt (0 ^ 2 + LB ^ 2) = LB by simp [hLB]] at hCostA
  rw [show Real.sqrt (0 ^ 2 + LB ^ 2 / (n : ℝ)) = LB / Real.sqrt (n : ℝ) by
    rw [zero_pow (by norm_num), zero_add, Real.sqrt_div (sq_nonneg LB), Real.sqrt_sq hLB]]
    at hCostB
  exact ⟨⟨ΩA, mA, PA, hPA, cA, CA, hRA, hUA, hCA, hSpA, hEqA, hDetA, hCoordsA,
      hCostA.trans_eq (by field_simp [hn_pos.ne', hε.ne'])⟩,
    ⟨ΩB, mB, PB, hPB, cB, CB, hRB, hUB, hIB, hSpB, hDetB, hCoordsB,
      hCostB.trans_eq (by field_simp [hn_pos.ne', hε.ne'])⟩,
    ⟨ΩC, mC, PC, hPC, cC, CC, hRC, hUC, hCC, hSpC, hAvgC, hDetC, hCoordsC,
      by simpa only [mul_zero, zero_div, add_zero] using hCostC⟩⟩

/-- Non-homogeneous quadratic specialization: `PermK` (`d = q * n`,
`p = 1 / n`) attains `s2w` complexity `O(d δ0 ‖A_avg‖/(nε) + d δ0 maxSmooth ‖A_i-A_avg‖/ε)`. -/
theorem eq_non_homog_quad {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} {A_avg : Matrix (Fin d) (Fin d) ℝ}
    {b : Fin n → EuclideanSpace ℝ (Fin d)} {c : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : ∀ i, (A i).IsSymm) (hA_avg : A_avg = (n : ℝ)⁻¹ • ∑ i : Fin n, A i)
    (hf : ∀ i, f i = quadObj (A i) (b i) (c i))
    {fStar ε : ℝ} (hBound : IsBoundedBelowBy fStar (avgObj f)) (hε : 0 < ε)
    (st0 : MarinaPState n d) (hw0 : ∀ i, st0.w i = st0.x)
    (hden : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A_avg‖ +
      Real.sqrt 2 * maxSmooth (fun i ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A i - A_avg)‖) *
        Real.sqrt (((n : ℝ) - 1) * (1 / (1 / (n : ℝ)) - 1))) :
    let L := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A_avg‖
    let LA := Real.sqrt 2 * maxSmooth (fun i ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A i - A_avg)‖)
    let p : ℝ := 1 / (n : ℝ)
    let ω_P : ℝ := (n : ℝ) - 1
    let δ0 : ℝ := initGap (avgObj f) fStar st0.x
    let γ := (L + LA * Real.sqrt (ω_P * (1 / p - 1)))⁻¹
    let T := max 1 ⌈2 * δ0 * (L + LA * Real.sqrt (ω_P * (1 / p - 1))) / ε⌉₊
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (coin : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
      IsMarinaPRandomness P p coin C ∧ (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
      (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
      (∀ t i, IsSparseCompressor q (C t i)) ∧ (∀ t s, HasExactAvg (fun i ↦ C t i s)) ∧
      (∃ tBest < T, IsEpsStationary P (avgObj f) ε
        (fun s ↦ (marinaPRun f γ coin C st0 tBest s).x)) ∧
      (∀ i : Fin n, Integrable (fun s ↦ (marinaPS2WTotalCoords f γ coin C st0 T i s : ℝ)) P ∧
        ∫ s, (marinaPS2WTotalCoords f γ coin C st0 T i s : ℝ) ∂P ≤
          commCost (bernoulliSparsifierCoords p d q) T) ∧
      commCost (bernoulliSparsifierCoords p d q) T ≤
        4 * ((d : ℝ) * δ0 * L / ((n : ℝ) * ε) + (d : ℝ) * δ0 * LA / ε) +
          2 * (d : ℝ) / (n : ℝ) :=
  cor_main_corollary hn hq hd (isSmooth_avgObj_quadObj hA hA_avg hf) hBound
    (theorem_gen_quad hA hA_avg hf) hε st0 hw0 hden

/-- Scalar-identity quadratic specialization (`A i = Li i • 1`, `A_avg = L_avg • 1`, L516–518):
contrasts `MARINA-P` `PermK` `s2w` complexity with `CORE`'s `A_avg.trace = d * L_avg`. -/
theorem eq_non_homog_quad_smul_one {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {Li : Fin n → ℝ} {L_avg : ℝ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    {A_avg : Matrix (Fin d) (Fin d) ℝ} {b : Fin n → EuclideanSpace ℝ (Fin d)} {c : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hLi : ∀ i, 0 ≤ Li i) (hA : ∀ i, A i = Li i • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hL_avg : L_avg = (n : ℝ)⁻¹ * ∑ i : Fin n, Li i)
    (hA_avg : A_avg = (n : ℝ)⁻¹ • ∑ i : Fin n, A i)
    (hf : ∀ i, f i = quadObj (A i) (b i) (c i))
    {fStar ε : ℝ} (hBound : IsBoundedBelowBy fStar (avgObj f)) (hε : 0 < ε)
    (st0 : MarinaPState n d) (hw0 : ∀ i, st0.w i = st0.x)
    (hden : 0 < L_avg +
      Real.sqrt 2 * maxSmooth (fun i ↦ |Li i - L_avg|) *
        Real.sqrt (((n : ℝ) - 1) * (1 / (1 / (n : ℝ)) - 1))) :
    let LA := Real.sqrt 2 * maxSmooth (fun i ↦ |Li i - L_avg|)
    let p : ℝ := 1 / (n : ℝ)
    let ω_P : ℝ := (n : ℝ) - 1
    let δ0 : ℝ := initGap (avgObj f) fStar st0.x
    let γ := (L_avg + LA * Real.sqrt (ω_P * (1 / p - 1)))⁻¹
    let T := max 1 ⌈2 * δ0 * (L_avg + LA * Real.sqrt (ω_P * (1 / p - 1))) / ε⌉₊
    A_avg.trace = (d : ℝ) * L_avg ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (coin : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d),
      IsMarinaPRandomness P p coin C ∧ (∀ t i, IsUnbiasedCompressor P ω_P (C t i)) ∧
      (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
      (∀ t i, IsSparseCompressor q (C t i)) ∧ (∀ t s, HasExactAvg (fun i ↦ C t i s)) ∧
      (∃ tBest < T, IsEpsStationary P (avgObj f) ε
        (fun s ↦ (marinaPRun f γ coin C st0 tBest s).x)) ∧
      (∀ i : Fin n, Integrable (fun s ↦ (marinaPS2WTotalCoords f γ coin C st0 T i s : ℝ)) P ∧
        ∫ s, (marinaPS2WTotalCoords f γ coin C st0 T i s : ℝ) ∂P ≤
          commCost (bernoulliSparsifierCoords p d q) T) ∧
      commCost (bernoulliSparsifierCoords p d q) T ≤
        4 * ((d : ℝ) * δ0 * L_avg / ((n : ℝ) * ε) + (d : ℝ) * δ0 * LA / ε) +
          2 * (d : ℝ) / (n : ℝ) := by
  have hd_pos : 0 < d := hd ▸ Nat.mul_pos hq hn
  have hsymm : ∀ i, (A i).IsSymm := fun i ↦ by rw [hA i]; exact Matrix.isSymm_one.smul (Li i)
  obtain ⟨_, _, hnorm_Aavg, htrace⟩ :=
    scalar_identity_quad_norms_and_trace hd_pos hLi hA hL_avg hA_avg
  exact ⟨htrace, cor_main_corollary hn hq hd (hnorm_Aavg ▸ isSmooth_avgObj_quadObj hsymm hA_avg hf)
    hBound (theorem_gen_quad_smul_one hd_pos hLi hA hL_avg hA_avg hf) hε st0 hw0 hden⟩

end Papers.arxiv_2402_06412
