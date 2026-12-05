module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Helder Rojas and Artem Logachov,
"Central Limit Theorem on Symmetric Kullback-Leibler (KL) Divergence",
arXiv:2401.16524 (v1), https://arxiv.org/abs/2401.16524v1.
Original paper copyright (c) 2024 Helder Rojas and Artem Logachov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2401_16524.Linearization

/-!
# Strong Law of Large Numbers and Central Limit Theorem for Symmetric KL Divergence

This module formalizes the two main theorems of `arXiv:2401.16524v1` (Section 2):

1. **Theorem 1 (, Law of Large Numbers)**: almost sure convergence
   $\lim_{n \to \infty} \eta_n = 0$ of the estimation error
   $\eta_n = \mathcal{D}_{\mathrm{KL}}^{\mathrm{sym}}(\hat{\mathbf{p}}_n \Vert \hat{\mathbf{q}}_n)
   - \mathcal{D}_{\mathrm{KL}}^{\mathrm{sym}}(\mathbf{p} \Vert \mathbf{q})$.
2. **Theorem 2 (, Central Limit Theorem)**: convergence in distribution
   $\sqrt{n}\eta_n \xrightarrow{d} \mathcal{N}(0, \sigma^2)$, proved via the Taylor-remainder
   and ratio-perturbation tail bounds (`27.11.11`, `11.09.11`, `27.11.1`, `26.11.1`, `27.11.7`,
   `27.11.8`), Slutsky's theorem (`MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge`),
   and Lemma 3.
3. **Intended-domain non-vacuity**: instantiation on `twoGroupMeasure` and a non-degenerate
   `Fin 2` distribution with strictly positive asymptotic variance `0 < klAsympVar`.

## Main declarations

- **Linearization coefficients and asymptotic variance**:
  `Papers.arxiv_2401_16524.klCoeffB`, `Papers.arxiv_2401_16524.klCoeffB_def`,
  `Papers.arxiv_2401_16524.klCoeffC`, `Papers.arxiv_2401_16524.klCoeffC_def`,
  `Papers.arxiv_2401_16524.klAsympVar`, `Papers.arxiv_2401_16524.klAsympVar_def`,
  `Papers.arxiv_2401_16524.klAsympVar_nonneg`.
- **Theorem 1 (, Law of Large Numbers)**:
  `Papers.arxiv_2401_16524.theorem_one_lln`,
  `Papers.arxiv_2401_16524.theorem_one_lln_twoGroup`.
- **Nonlinear-to-linear coupling (`26.11.1`, `27.11.7`, `27.11.8`) and Theorem 2**:
  `Papers.arxiv_2401_16524.exists_sqrt_decay_symKLError_sub_lin`,
  `Papers.arxiv_2401_16524.theorem_two_clt`,
  `Papers.arxiv_2401_16524.theorem_two_clt_twoGroup`,
  `Papers.arxiv_2401_16524.exists_nondegenerate_twoGroup_clt`.

## Source correspondence

- Theorem 1 of `arXiv:2401.16524v1`:
  `Papers.arxiv_2401_16524.theorem_one_lln`,
  `Papers.arxiv_2401_16524.theorem_one_lln_twoGroup`.
- Equations (`27.11.11`), (`11.09.11`), (`27.11.1`), (`26.11.1`), (`27.11.7`), (`27.11.8`), and
  Theorem 2 of `arXiv:2401.16524v1`:
  `Papers.arxiv_2401_16524.klCoeffB`, `Papers.arxiv_2401_16524.klCoeffC`,
  `Papers.arxiv_2401_16524.klAsympVar`,
  `Papers.arxiv_2401_16524.exists_sqrt_decay_symKLError_sub_lin`,
  `Papers.arxiv_2401_16524.theorem_two_clt`,
  `Papers.arxiv_2401_16524.theorem_two_clt_twoGroup`.

## Formalization Notes

- In Theorem 2, the printed asymptotic variance omits the factors $1/p$ and $1/q$
  on the group-centering terms and leaves an unnormalized $\sum_{i=1}^n$ inside the expectation;
  `Papers.arxiv_2401_16524.klAsympVar` and `Papers.arxiv_2401_16524.theorem_two_clt` use the
  true asymptotic variance $\mathbf{E}[W_0^2]$.
-/

public section

namespace Papers.arxiv_2401_16524

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Asymptotic coefficients and variance for symmetric KL divergence -/

section AsympParams

variable {Ω α : Type*}

/-- Asymptotic coefficient $b_a = 1 + \ln(p_a / q_a) - q_a / p_a$ in Theorem 2. -/
noncomputable def klCoeffB (pVec qVec : α → ℝ) (a : α) : ℝ :=
  1 + Real.log (pVec a / qVec a) - qVec a / pVec a

/-- Definitional unfolding of `klCoeffB`. -/
theorem klCoeffB_def (pVec qVec : α → ℝ) (a : α) :
    klCoeffB pVec qVec a = 1 + Real.log (pVec a / qVec a) - qVec a / pVec a := by
  rfl

/-- Asymptotic coefficient $c_a = 1 + \ln(q_a / p_a) - p_a / q_a$ in Theorem 2. -/
noncomputable def klCoeffC (pVec qVec : α → ℝ) (a : α) : ℝ :=
  1 + Real.log (qVec a / pVec a) - pVec a / qVec a

/-- Definitional unfolding of `klCoeffC`. -/
theorem klCoeffC_def (pVec qVec : α → ℝ) (a : α) :
    klCoeffC pVec qVec a = 1 + Real.log (qVec a / pVec a) - pVec a / qVec a := by
  rfl

/-- True asymptotic variance $\sigma^2 = \mathbf{E}[W_0^2]$ in Theorem 2. -/
noncomputable def klAsympVar [Fintype α] [MeasurableSpace Ω] (X : ℕ → Ω → α)
    (Y : ℕ → Ω → Fin 2) (P : Measure Ω) : ℝ :=
  linAsympVar X Y P
    (klCoeffB (condProbOne X Y P) (condProbZero X Y P))
    (klCoeffC (condProbOne X Y P) (condProbZero X Y P))

/-- Definitional unfolding of `klAsympVar`. -/
theorem klAsympVar_def [Fintype α] [MeasurableSpace Ω] (X : ℕ → Ω → α)
    (Y : ℕ → Ω → Fin 2) (P : Measure Ω) :
    klAsympVar X Y P =
      linAsympVar X Y P
        (klCoeffB (condProbOne X Y P) (condProbZero X Y P))
        (klCoeffC (condProbOne X Y P) (condProbZero X Y P)) := by
  rfl

/-- `klAsympVar X Y P` is nonnegative. -/
theorem klAsympVar_nonneg [Fintype α] [MeasurableSpace Ω] (X : ℕ → Ω → α)
    (Y : ℕ → Ω → Fin 2) (P : Measure Ω) :
    0 ≤ klAsympVar X Y P :=
  linAsympVar_nonneg X Y P _ _

end AsympParams

/-! ### 2. Theorem 1: Law of Large Numbers -/

section LawOfLargeNumbers

private lemma strong_law_indicator_event {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → β}
    (hW0 : Measurable (W 0)) (hindep : iIndepFun W P)
    (hident : ∀ i, IdentDistrib (W i) (W 0) P P)
    {S : Set β} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ({ω' | W i ω' ∈ S} : Set Ω).indicator 1 ω)
      atTop (𝓝 (P.real {ω | W 0 ω ∈ S})) := by
  let f : β → ℝ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  let Z : ℕ → Ω → ℝ := fun i ω ↦ f (W i ω)
  have hm0 : MeasurableSet {ω | W 0 ω ∈ S} := hW0 hS
  have hint0 : Integrable (Z 0) P := by
    have heq : Z 0 = ({ω' | W 0 ω' ∈ S} : Set Ω).indicator 1 := by
      ext ω; by_cases h : W 0 ω ∈ S <;> simp [Z, f, h]
    rw [heq]; exact (integrable_const (1 : ℝ)).indicator hm0
  have hpair : Pairwise (fun i j ↦ IndepFun (Z i) (Z j) P) :=
    fun _ _ hij ↦ (hindep.comp (fun _ ↦ f) (fun _ ↦ hf)).indepFun hij
  have hid : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦ (hident i).comp hf
  have hslln := strong_law_ae Z hint0 hpair hid
  have hmean : P[Z 0] = P.real {ω | W 0 ω ∈ S} := by
    have heq : Z 0 = ({ω' | W 0 ω' ∈ S} : Set Ω).indicator 1 := by
      ext ω; by_cases h : W 0 ω ∈ S <;> simp [Z, f, h]
    rw [heq, integral_indicator_one hm0]
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  convert hω using 2 with n
  rw [smul_eq_mul]
  congr 1

/-- **Theorem 1 (, Law of Large Numbers) of `arXiv:2401.16524v1`**: under i.i.d.
sampling with strictly positive group probabilities (`0 < probOne Y P`, `0 < probZero Y P`) and
strictly positive conditional cell probabilities (`0 < condProbOne X Y P a`,
`0 < condProbZero X Y P a`), the plug-in symmetric KL estimation error `symKLError X Y P n`
converges to `0` almost surely as `n → ∞`. -/
theorem theorem_one_lln {Ω α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hq0 : 0 < probZero Y P)
    (hpVec0 : ∀ a, 0 < condProbOne X Y P a) (hqVec0 : ∀ a, 0 < condProbZero X Y P a) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ symKLError X Y P n ω) atTop (𝓝 0) := by
  have hg1 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ empGroupOne Y n ω) atTop (𝓝 (probOne Y P)) := by
    have h := strong_law_indicator_event (hY 0)
      (hindep.comp (fun _ z ↦ z.2) (fun _ ↦ measurable_snd))
      (fun i ↦ (hident i).comp measurable_snd)
      (measurableSet_singleton (1 : Fin 2))
    filter_upwards [h] with ω hω
    simpa only [empGroupOne_def, probOne_def, Set.mem_singleton_iff] using hω
  have hg0 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ empGroupZero Y n ω) atTop (𝓝 (probZero Y P)) := by
    have h := strong_law_indicator_event (hY 0)
      (hindep.comp (fun _ z ↦ z.2) (fun _ ↦ measurable_snd))
      (fun i ↦ (hident i).comp measurable_snd)
      (measurableSet_singleton (0 : Fin 2))
    filter_upwards [h] with ω hω
    simpa only [empGroupZero_def, probZero_def, Set.mem_singleton_iff] using hω
  have hj1 : ∀ a : α, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ empJointOne X Y n ω a) atTop
        (𝓝 (probOne Y P * condProbOne X Y P a)) := fun a ↦ by
    have hm : MeasurableSet ({z : α × Fin 2 | z.1 = a ∧ z.2 = 1}) :=
      (measurable_fst (measurableSet_singleton a)).inter
        (measurable_snd (measurableSet_singleton 1))
    have h := strong_law_indicator_event ((hX 0).prodMk (hY 0)) hindep hident hm
    rw [mul_condProbOne (hY 0) hp0 a]
    filter_upwards [h] with ω hω
    convert hω using 2 with n
    simp [empJointOne_def]
  have hj0 : ∀ a : α, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ empJointZero X Y n ω a) atTop
        (𝓝 (probZero Y P * condProbZero X Y P a)) := fun a ↦ by
    have hm : MeasurableSet ({z : α × Fin 2 | z.1 = a ∧ z.2 = 0}) :=
      (measurable_fst (measurableSet_singleton a)).inter
        (measurable_snd (measurableSet_singleton 0))
    have h := strong_law_indicator_event ((hX 0).prodMk (hY 0)) hindep hident hm
    rw [mul_condProbZero (hY 0) hq0 a]
    filter_upwards [h] with ω hω
    convert hω using 2 with n
    simp [empJointZero_def]
  have hj1_all : ∀ᵐ ω ∂P, ∀ a : α,
      Tendsto (fun n : ℕ ↦ empJointOne X Y n ω a) atTop
        (𝓝 (probOne Y P * condProbOne X Y P a)) :=
    ae_all_iff.2 hj1
  have hj0_all : ∀ᵐ ω ∂P, ∀ a : α,
      Tendsto (fun n : ℕ ↦ empJointZero X Y n ω a) atTop
        (𝓝 (probZero Y P * condProbZero X Y P a)) :=
    ae_all_iff.2 hj0
  filter_upwards [hg1, hg0, hj1_all, hj0_all] with ω hwg1 hwg0 hwj1 hwj0
  have hterm (a : α) :
      Tendsto (fun n : ℕ ↦ (empProbOne X Y n ω a - empProbZero X Y n ω a) *
          Real.log (empProbOne X Y n ω a / empProbZero X Y n ω a))
        atTop (𝓝 ((condProbOne X Y P a - condProbZero X Y P a) *
          Real.log (condProbOne X Y P a / condProbZero X Y P a))) := by
    have hp_lim :
        Tendsto (fun n : ℕ ↦ empProbOne X Y n ω a) atTop (𝓝 (condProbOne X Y P a)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ empJointOne X Y n ω a / empGroupOne Y n ω) atTop
          (𝓝 ((probOne Y P * condProbOne X Y P a) / probOne Y P)) :=
        (hwj1 a).div hwg1 hp0.ne'
      rw [mul_div_cancel_left₀ _ hp0.ne'] at hdiv
      simpa only [empProbOne_eq_empJointOne_div] using hdiv
    have hq_lim :
        Tendsto (fun n : ℕ ↦ empProbZero X Y n ω a) atTop (𝓝 (condProbZero X Y P a)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ empJointZero X Y n ω a / empGroupZero Y n ω) atTop
          (𝓝 ((probZero Y P * condProbZero X Y P a) / probZero Y P)) :=
        (hwj0 a).div hwg0 hq0.ne'
      rw [mul_div_cancel_left₀ _ hq0.ne'] at hdiv
      simpa only [empProbZero_eq_empJointZero_div] using hdiv
    have hratio :
        Tendsto (fun n : ℕ ↦ empProbOne X Y n ω a / empProbZero X Y n ω a) atTop
          (𝓝 (condProbOne X Y P a / condProbZero X Y P a)) :=
      hp_lim.div hq_lim (hqVec0 a).ne'
    have hlog :
        Tendsto (fun n : ℕ ↦ Real.log (empProbOne X Y n ω a / empProbZero X Y n ω a)) atTop
          (𝓝 (Real.log (condProbOne X Y P a / condProbZero X Y P a))) :=
      (Real.continuousAt_log (div_pos (hpVec0 a) (hqVec0 a)).ne').tendsto.comp hratio
    exact (hp_lim.sub hq_lim).mul hlog
  have hsum_finset : ∀ s : Finset α,
      Tendsto (fun n : ℕ ↦ ∑ a ∈ s, (empProbOne X Y n ω a - empProbZero X Y n ω a) *
          Real.log (empProbOne X Y n ω a / empProbZero X Y n ω a))
        atTop (𝓝 (∑ a ∈ s, (condProbOne X Y P a - condProbZero X Y P a) *
          Real.log (condProbOne X Y P a / condProbZero X Y P a))) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  have hsum : Tendsto (fun n : ℕ ↦ symKLEstimator X Y n ω) atTop
      (𝓝 (symKLDivVec (condProbOne X Y P) (condProbZero X Y P))) := by
    simp_rw [symKLEstimator_def, symKLDivVec_def]
    exact hsum_finset Finset.univ
  have hsub : Tendsto (fun n : ℕ ↦ symKLEstimator X Y n ω -
      symKLDivVec (condProbOne X Y P) (condProbZero X Y P)) atTop
      (𝓝 (symKLDivVec (condProbOne X Y P) (condProbZero X Y P) -
        symKLDivVec (condProbOne X Y P) (condProbZero X Y P))) :=
    hsum.sub tendsto_const_nhds
  rw [sub_self] at hsub
  simpa only [symKLError_def] using hsub

/-- Specialization of Theorem 1 to the canonical two-group product probability
space `twoGroupMeasure`. -/
theorem theorem_one_lln_twoGroup {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {pVec qVec : α → ℝ} (hpVec0 : ∀ a, 0 < pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 < qVec a) (hqVec1 : ∑ a, qVec a = 1) :
    ∀ᵐ ω ∂(twoGroupMeasure hp0 hp1 (fun a ↦ (hpVec0 a).le) hpVec1
        (fun a ↦ (hqVec0 a).le) hqVec1),
      Tendsto
        (fun n : ℕ ↦ symKLError twoGroupX twoGroupY
          (twoGroupMeasure hp0 hp1 (fun a ↦ (hpVec0 a).le) hpVec1
            (fun a ↦ (hqVec0 a).le) hqVec1) n ω)
        atTop (𝓝 0) :=
  theorem_one_lln measurable_twoGroupX measurable_twoGroupY
    (iIndepFun_twoGroup hp0 hp1 (fun a ↦ (hpVec0 a).le) hpVec1 (fun a ↦ (hqVec0 a).le) hqVec1)
    (identDistrib_twoGroup hp0 hp1 (fun a ↦ (hpVec0 a).le) hpVec1 (fun a ↦ (hqVec0 a).le) hqVec1)
    (by simp [hp0]) (by simp [sub_pos.2 hp1])
    (fun a ↦ by simp [hpVec0 a]) (fun a ↦ by simp [hqVec0 a])

end LawOfLargeNumbers

/-! ### 3. Nonlinear-to-linear coupling (`27.11.11`–`27.11.8`) and Theorem 2 -/

section CentralLimitTheorem

private lemma abs_log_one_add_sub_le_two_mul_sq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx_lo : -(1 / 2 : ℝ) ≤ x := (abs_le.1 hx).1
  have h1x : 1 / 2 ≤ 1 + x := by linarith
  have h1x_pos : 0 < 1 + x := by linarith
  have hupper : Real.log (1 + x) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos h1x_pos]
  have hlower : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) :=
    Real.one_sub_inv_le_log_of_pos h1x_pos
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hupper)]
  have hdiff_eq : x - (1 - (1 + x)⁻¹) = x ^ 2 / (1 + x) := by
    field_simp [h1x_pos.ne']
    ring
  have hdiv_le : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ h1x_pos]
    nlinarith [sq_nonneg x]
  linarith

private lemma symKL_term_decomp {phat qhat pa qa : ℝ}
    (hphat : 0 < phat) (hqhat : 0 < qhat) (hpa : 0 < pa) (hqa : 0 < qa) :
    (phat - qhat) * Real.log (phat / qhat) - (pa - qa) * Real.log (pa / qa) -
        ((phat - pa) * klCoeffB (fun _ : Unit ↦ pa) (fun _ : Unit ↦ qa) () +
          (qhat - qa) * klCoeffC (fun _ : Unit ↦ pa) (fun _ : Unit ↦ qa) ()) =
      ((phat - pa) - (qhat - qa)) * (Real.log (phat / qhat) - Real.log (pa / qa)) +
        (pa - qa) *
          (Real.log (1 + (phat * qa - pa * qhat) / (pa * qhat)) -
            (phat * qa - pa * qhat) / (pa * qhat)) +
        (pa - qa) *
          ((phat * qa - pa * qhat) / (pa * qhat) -
            (phat * qa - pa * qhat) / (pa * qa)) := by
  have hratio : phat * qa / (pa * qhat) = 1 + (phat * qa - pa * qhat) / (pa * qhat) := by
    field_simp [hpa.ne', hqhat.ne']
    ring
  have hlog_quot : Real.log (phat / qhat) - Real.log (pa / qa) =
      Real.log (1 + (phat * qa - pa * qhat) / (pa * qhat)) := by
    rw [← hratio, Real.log_div hphat.ne' hqhat.ne', Real.log_div hpa.ne' hqa.ne',
      Real.log_div (mul_pos hphat hqa).ne' (mul_pos hpa hqhat).ne',
      Real.log_mul hphat.ne' hqa.ne', Real.log_mul hpa.ne' hqhat.ne']
    ring
  have hlin_id :
      ((phat - pa) - (qhat - qa)) * Real.log (pa / qa) +
        (pa - qa) * ((phat * qa - pa * qhat) / (pa * qa)) =
      (phat - pa) * klCoeffB (fun _ : Unit ↦ pa) (fun _ : Unit ↦ qa) () +
        (qhat - qa) * klCoeffC (fun _ : Unit ↦ pa) (fun _ : Unit ↦ qa) () := by
    simp only [klCoeffB_def, klCoeffC_def, Real.log_div hpa.ne' hqa.ne',
      Real.log_div hqa.ne' hpa.ne']
    field_simp [hpa.ne', hqa.ne']
    ring
  rw [← hlin_id, ← hlog_quot]
  ring

private lemma z_ratio_diff_bound {phat qhat pa qa : ℝ}
    (hpa : 0 < pa) (hqa : 0 < qa) (hq_half : qa / 2 ≤ qhat) :
    |(phat * qa - pa * qhat) / (pa * qhat) - (phat * qa - pa * qhat) / (pa * qa)| ≤
      (2 / pa) * |phat - pa| * |(qhat - qa) / qa| +
        (2 / qa) * |qhat - qa| * |(qhat - qa) / qa| := by
  have hqhat : 0 < qhat := (half_pos hqa).trans_le hq_half
  set v : ℝ := (qhat - qa) / qa
  have hqhat_eq : qhat = qa * (1 + v) := by dsimp only [v]; field_simp [hqa.ne']; ring
  have h1v : 1 / 2 ≤ 1 + v := by
    have : qhat = qa * (1 + v) := hqhat_eq
    nlinarith
  have h1v_pos : 0 < 1 + v := by linarith
  have hid : (phat * qa - pa * qhat) / (pa * qhat) - (phat * qa - pa * qhat) / (pa * qa) =
      -((phat - pa) / pa - v) * (v / (1 + v)) := by
    rw [hqhat_eq]
    field_simp [hpa.ne', hqa.ne', h1v_pos.ne']
    ring
  rw [hid, abs_mul, abs_neg, abs_div, abs_of_pos h1v_pos]
  have hv_div : |v| / (1 + v) ≤ 2 * |v| := by
    rw [div_le_iff₀ h1v_pos]; nlinarith [abs_nonneg v]
  have hsub_le : |(phat - pa) / pa - v| ≤ |phat - pa| / pa + |v| := by
    calc
      |(phat - pa) / pa - v|
        ≤ |(phat - pa) / pa| + |v| := abs_sub _ _
      _ = |phat - pa| / pa + |v| := by rw [abs_div, abs_of_pos hpa]
  calc
    |(phat - pa) / pa - v| * (|v| / (1 + v))
      ≤ (|phat - pa| / pa + |v|) * (2 * |v|) :=
        mul_le_mul hsub_le hv_div (div_nonneg (abs_nonneg _) h1v_pos.le) (by positivity)
    _ = (2 / pa) * |phat - pa| * |v| + (2 / qa) * |qhat - qa| * |v| := by
        dsimp only [v]; rw [abs_div, abs_of_pos hqa]; ring

private lemma z_abs_bound {phat qhat pa qa : ℝ}
    (hpa : 0 < pa) (hqa : 0 < qa) (hq_half : qa / 2 ≤ qhat) :
    |(phat * qa - pa * qhat) / (pa * qhat)| ≤
      (2 / pa) * |phat - pa| + (2 / qa) * |qhat - qa| := by
  have hqhat : 0 < qhat := (half_pos hqa).trans_le hq_half
  have hnum : phat * qa - pa * qhat = qa * (phat - pa) - pa * (qhat - qa) := by ring
  rw [hnum, abs_div, abs_of_pos (mul_pos hpa hqhat)]
  have htri : |qa * (phat - pa) - pa * (qhat - qa)| ≤ qa * |phat - pa| + pa * |qhat - qa| := by
    calc
      |qa * (phat - pa) - pa * (qhat - qa)|
        ≤ |qa * (phat - pa)| + |pa * (qhat - qa)| := abs_sub _ _
      _ = qa * |phat - pa| + pa * |qhat - qa| := by
          rw [abs_mul, abs_mul, abs_of_pos hqa, abs_of_pos hpa]
  have hlow : pa * (qa / 2) ≤ pa * qhat := mul_le_mul_of_nonneg_left hq_half hpa.le
  calc
    |qa * (phat - pa) - pa * (qhat - qa)| / (pa * qhat)
      ≤ (qa * |phat - pa| + pa * |qhat - qa|) / (pa * (qa / 2)) :=
        div_le_div₀ (by positivity) htri (by positivity) hlow
    _ = (2 / pa) * |phat - pa| + (2 / qa) * |qhat - qa| := by
        field_simp [hpa.ne', hqa.ne']

private lemma exists_sqrt_decay_two_term_base {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {A B K L : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hbase : ∀ {g : ℝ}, 0 < g → ∀ n : ℕ,
      P.real {ω | g < |f n ω|} ≤ K * Real.exp (-(n : ℝ) * g ^ 2 * A) + L * Real.exp (-(n : ℝ) * B))
    {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ n : ℕ,
      P.real {ω | c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ < |f n ω|} ≤
        (K + L) * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  refine ⟨min (A * c ^ 2) B, lt_min (by positivity) hB, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one]
    have hset : {ω | c * ((0 : ℝ) ^ (1 / 4 : ℝ))⁻¹ < |f 0 ω|} = {ω | 0 < |f 0 ω|} := by
      ext ω; simp
    rw [hset]
    let S : ℕ → Set Ω := fun m ↦ {ω | 1 / ((m : ℝ) + 1) < |f 0 ω|}
    have hmono : Monotone S := by
      intro m k hmk ω hω
      simp only [S, Set.mem_ofPred_eq] at hω ⊢
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmk 1)
      exact hle.trans_lt hω
    have hunion : (⋃ m : ℕ, S m) = {ω | 0 < |f 0 ω|} := by
      ext ω
      simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨m, hm⟩
        exact lt_trans (by positivity) hm
      · intro hpos
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
        exact ⟨m, hm⟩
    have hbound_m (m : ℕ) : P (S m) ≤ ENNReal.ofReal (K + L) := by
      have hm := hbase (show 0 < 1 / ((m : ℝ) + 1) by positivity) 0
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at hm
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (S m))]
      exact ENNReal.ofReal_le_ofReal hm
    have hunion_le : P (⋃ m : ℕ, S m) ≤ ENNReal.ofReal (K + L) :=
      le_of_tendsto' (tendsto_measure_iUnion_atTop hmono) hbound_m
    rw [← hunion, measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hunion_le).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg hK hL))
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨Nat.cast_nonneg n, by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn); nlinarith⟩
    have hrpow : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
    have hpow : (n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 = c ^ 2 * Real.sqrt (n : ℝ) := by
      rw [mul_pow, inv_pow, hrpow, ← mul_assoc, mul_comm (n : ℝ) (c ^ 2), mul_assoc]
      congr 1
      calc
        (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ =
            (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ))⁻¹ := by
          rw [Real.mul_self_sqrt hn_pos.le]
        _ = Real.sqrt (n : ℝ) := mul_inv_cancel_right₀ (Real.sqrt_pos.2 hn_pos).ne' _
    have hg : 0 < c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by positivity
    have e1 : Real.exp (-(n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 * A) ≤
        Real.exp (-min (A * c ^ 2) B * Real.sqrt (n : ℝ)) := by
      refine Real.exp_le_exp.2 ?_
      rw [show -(n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 * A =
          -((n : ℝ) * (c * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2) * A by ring, hpow]
      nlinarith [min_le_left (A * c ^ 2) B, Real.sqrt_nonneg (n : ℝ)]
    have e2 : Real.exp (-(n : ℝ) * B) ≤ Real.exp (-min (A * c ^ 2) B * Real.sqrt (n : ℝ)) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith [min_le_right (A * c ^ 2) B, Real.sqrt_nonneg (n : ℝ)]
    refine (hbase hg n).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left e1 hK, mul_le_mul_of_nonneg_left e2 hL]

section Coupling

variable {Ω α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}

private lemma coord_nonlinear_rem_le {pa qa phat qhat ε rn q : ℝ}
    (hpa : 0 < pa) (hqa : 0 < qa) (hε : 0 < ε) (hrn : 0 < rn) (hq_nonneg : 0 ≤ q)
    (hsq_q : q ^ 2 = rn⁻¹)
    (hp_half : pa / 2 ≤ phat) (hq_half : qa / 2 ≤ qhat)
    (hp_eighth : |phat - pa| ≤ pa / 8) (hq_eighth : |qhat - qa| ≤ qa / 8)
    (hp_c1 : |phat - pa| ≤ Real.sqrt (ε / 6) * q)
    (hq_c1 : |qhat - qa| ≤ Real.sqrt (ε / 6) * q)
    (hl_c1 : |Real.log (phat * qa / (pa * qhat))| ≤ Real.sqrt (ε / 6) * q)
    (hp_c2 : |phat - pa| ≤ (pa * Real.sqrt (ε / (96 * (|pa - qa| + 1)))) * q)
    (hq_c3 : |qhat - qa| ≤ (qa * Real.sqrt (ε / (96 * (|pa - qa| + 1)))) * q) :
    |rn * (((phat - qhat) * Real.log (phat / qhat) - (pa - qa) * Real.log (pa / qa)) -
      ((phat - pa) * klCoeffB (fun _ : Unit ↦ pa) (fun _ : Unit ↦ qa) () +
        (qhat - qa) * klCoeffC (fun _ : Unit ↦ pa) (fun _ : Unit ↦ qa) ()))| ≤ ε := by
  have hphat_pos : 0 < phat := (half_pos hpa).trans_le hp_half
  have hqhat_pos : 0 < qhat := (half_pos hqa).trans_le hq_half
  set diffCoeff : ℝ := |pa - qa| + 1
  have hdiffCoeff : 0 < diffCoeff := by dsimp only [diffCoeff]; positivity
  set s1 : ℝ := Real.sqrt (ε / 6)
  set s2 : ℝ := Real.sqrt (ε / (96 * diffCoeff))
  have hs1 : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs2 : 0 ≤ s2 := Real.sqrt_nonneg _
  have hdecomp := symKL_term_decomp hphat_pos hqhat_pos hpa hqa
  have hlog_eq : Real.log (phat / qhat) - Real.log (pa / qa) =
      Real.log (phat * qa / (pa * qhat)) := by
    rw [Real.log_div hphat_pos.ne' hqhat_pos.ne', Real.log_div hpa.ne' hqa.ne',
      Real.log_div (mul_pos hphat_pos hqa).ne' (mul_pos hpa hqhat_pos).ne',
      Real.log_mul hphat_pos.ne' hqa.ne', Real.log_mul hpa.ne' hqhat_pos.ne']
    ring
  have ht1 : rn *
      |((phat - pa) - (qhat - qa)) * (Real.log (phat / qhat) - Real.log (pa / qa))| ≤ ε / 3 := by
    rw [hlog_eq, abs_mul]
    have hsub_abs : |(phat - pa) - (qhat - qa)| ≤ 2 * (s1 * q) := by
      linarith [abs_sub (phat - pa) (qhat - qa)]
    have hprod : |(phat - pa) - (qhat - qa)| * |Real.log (phat * qa / (pa * qhat))| ≤
        (2 * (s1 * q)) * (s1 * q) := by gcongr
    have hrhs : rn * ((2 * (s1 * q)) * (s1 * q)) = ε / 3 := by
      calc
        rn * ((2 * (s1 * q)) * (s1 * q)) = 2 * (s1 * s1) * (rn * q ^ 2) := by ring
        _ = 2 * (ε / 6) * (rn * rn⁻¹) := by
            dsimp only [s1]; rw [Real.mul_self_sqrt (by positivity), hsq_q]
        _ = ε / 3 := by rw [mul_inv_cancel₀ hrn.ne', mul_one]; ring
    nlinarith [mul_le_mul_of_nonneg_left hprod hrn.le]
  set z : ℝ := (phat * qa - pa * qhat) / (pa * qhat)
  have hz_bound := z_abs_bound (phat := phat) hpa hqa hq_half
  have hz_le_half : |z| ≤ 1 / 2 := by
    have h1 : (2 / pa) * |phat - pa| ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hp_eighth (by positivity : 0 ≤ 2 / pa)
      have heq : (2 / pa) * (pa / 8) = 1 / 4 := by field_simp [hpa.ne']; ring
      linarith
    have h2 : (2 / qa) * |qhat - qa| ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hq_eighth (by positivity : 0 ≤ 2 / qa)
      have heq : (2 / qa) * (qa / 8) = 1 / 4 := by field_simp [hqa.ne']; ring
      linarith
    linarith
  have hp_scaled : (2 / pa) * |phat - pa| ≤ 2 * s2 * q := by
    have := mul_le_mul_of_nonneg_left hp_c2 (by positivity : 0 ≤ 2 / pa)
    have heq : (2 / pa) * ((pa * s2) * q) = 2 * s2 * q := by field_simp [hpa.ne']
    linarith
  have hq_scaled : (2 / qa) * |qhat - qa| ≤ 2 * s2 * q := by
    have := mul_le_mul_of_nonneg_left hq_c3 (by positivity : 0 ≤ 2 / qa)
    have heq : (2 / qa) * ((qa * s2) * q) = 2 * s2 * q := by field_simp [hqa.ne']
    linarith
  have hz_le_step : |z| ≤ 4 * s2 * q := by linarith
  have hdiff_le : |pa - qa| ≤ diffCoeff := by dsimp only [diffCoeff]; linarith
  have ht2 : rn * |(pa - qa) * (Real.log (1 + z) - z)| ≤ ε / 3 := by
    rw [abs_mul]
    have hz_sq : z ^ 2 ≤ (4 * s2 * q) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq.2 (by
        rw [abs_of_nonneg (abs_nonneg _),
          abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs2) hq_nonneg)]
        exact hz_le_step)
    have hlog_taylor : |Real.log (1 + z) - z| ≤ 2 * (4 * s2 * q) ^ 2 :=
      (abs_log_one_add_sub_le_two_mul_sq hz_le_half).trans (by nlinarith)
    have hrhs : rn * (diffCoeff * (2 * (4 * s2 * q) ^ 2)) = ε / 3 := by
      calc
        rn * (diffCoeff * (2 * (4 * s2 * q) ^ 2)) =
            32 * diffCoeff * s2 ^ 2 * (rn * q ^ 2) := by ring
        _ = 32 * diffCoeff * (ε / (96 * diffCoeff)) * (rn * rn⁻¹) := by
            dsimp only [s2]; rw [Real.sq_sqrt (by positivity), hsq_q]
        _ = ε / 3 := by
            rw [mul_inv_cancel₀ hrn.ne', mul_one]; field_simp [hdiffCoeff.ne']; ring
    have hstep : rn * (|pa - qa| * |Real.log (1 + z) - z|) ≤
        rn * (diffCoeff * (2 * (4 * s2 * q) ^ 2)) := by gcongr
    linarith
  have ht3 : rn * |(pa - qa) * (z - (phat * qa - pa * qhat) / (pa * qa))| ≤ ε / 3 := by
    rw [abs_mul]
    have hz_diff := z_ratio_diff_bound (phat := phat) hpa hqa hq_half
    have hv_term : |(qhat - qa) / qa| ≤ s2 * q := by
      rw [abs_div, abs_of_pos hqa, div_le_iff₀ hqa]
      linarith [show s2 * q * qa = (qa * s2) * q by ring]
    have hprod_le :
        (2 / pa) * |phat - pa| * |(qhat - qa) / qa| +
          (2 / qa) * |qhat - qa| * |(qhat - qa) / qa| ≤ 4 * (s2 * q) ^ 2 := by
      have h1 : (2 / pa) * |phat - pa| * |(qhat - qa) / qa| ≤ (2 * s2 * q) * (s2 * q) := by gcongr
      have h2 : (2 / qa) * |qhat - qa| * |(qhat - qa) / qa| ≤ (2 * s2 * q) * (s2 * q) := by gcongr
      linarith [show (2 * s2 * q) * (s2 * q) + (2 * s2 * q) * (s2 * q) = 4 * (s2 * q) ^ 2 by ring]
    have hrhs : rn * (diffCoeff * (4 * (s2 * q) ^ 2)) = ε / 24 := by
      calc
        rn * (diffCoeff * (4 * (s2 * q) ^ 2)) = 4 * diffCoeff * s2 ^ 2 * (rn * q ^ 2) := by ring
        _ = 4 * diffCoeff * (ε / (96 * diffCoeff)) * (rn * rn⁻¹) := by
            dsimp only [s2]; rw [Real.sq_sqrt (by positivity), hsq_q]
        _ = ε / 24 := by
            rw [mul_inv_cancel₀ hrn.ne', mul_one]; field_simp [hdiffCoeff.ne']; ring
    have hstep : rn * (|pa - qa| * |z - (phat * qa - pa * qhat) / (pa * qa)|) ≤
        rn * (diffCoeff * (4 * (s2 * q) ^ 2)) := by
      gcongr
      exact hz_diff.trans hprod_le
    linarith
  rw [hdecomp, abs_mul, abs_of_pos hrn]
  have htri := abs_add_le
    (((phat - pa) - (qhat - qa)) * (Real.log (phat / qhat) - Real.log (pa / qa)) +
      (pa - qa) * (Real.log (1 + z) - z))
    ((pa - qa) * (z - (phat * qa - pa * qhat) / (pa * qa)))
  have htri1 := abs_add_le
    (((phat - pa) - (qhat - qa)) * (Real.log (phat / qhat) - Real.log (pa / qa)))
    ((pa - qa) * (Real.log (1 + z) - z))
  have hbound : rn *
      |((phat - pa) - (qhat - qa)) * (Real.log (phat / qhat) - Real.log (pa / qa)) +
        (pa - qa) * (Real.log (1 + z) - z) +
        (pa - qa) * (z - (phat * qa - pa * qhat) / (pa * qa))| ≤
      rn * |((phat - pa) - (qhat - qa)) * (Real.log (phat / qhat) - Real.log (pa / qa))| +
        rn * |(pa - qa) * (Real.log (1 + z) - z)| +
        rn * |(pa - qa) * (z - (phat * qa - pa * qhat) / (pa * qa))| := by
    nlinarith
  linarith

private lemma exists_sqrt_decay_coord_nonlinear_rem
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hq0 : 0 < probZero Y P)
    (hpVec0 : ∀ a, 0 < condProbOne X Y P a) (hqVec0 : ∀ a, 0 < condProbZero X Y P a)
    {ε : ℝ} (hε : 0 < ε) (a : α) :
    ∃ C₁ > 0, ∃ C > 0, ∀ n : ℕ,
      P.real {ω : Ω | ε < |Real.sqrt (n : ℝ) *
        (((empProbOne X Y n ω a - empProbZero X Y n ω a) *
            Real.log (empProbOne X Y n ω a / empProbZero X Y n ω a) -
          (condProbOne X Y P a - condProbZero X Y P a) *
            Real.log (condProbOne X Y P a / condProbZero X Y P a)) -
          ((empProbOne X Y n ω a - condProbOne X Y P a) *
              klCoeffB (condProbOne X Y P) (condProbZero X Y P) a +
            (empProbZero X Y n ω a - condProbZero X Y P a) *
              klCoeffC (condProbOne X Y P) (condProbZero X Y P) a))|} ≤
        C₁ * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  set pa := condProbOne X Y P a
  set qa := condProbZero X Y P a
  have hpa : 0 < pa := hpVec0 a
  have hqa : 0 < qa := hqVec0 a
  have hklB : klCoeffB (fun _ : Unit ↦ pa) (fun _ : Unit ↦ qa) () =
      klCoeffB (condProbOne X Y P) (condProbZero X Y P) a := rfl
  have hklC : klCoeffC (fun _ : Unit ↦ pa) (fun _ : Unit ↦ qa) () =
      klCoeffC (condProbOne X Y P) (condProbZero X Y P) a := rfl
  let diffCoeff := |pa - qa| + 1
  have hdiffCoeff : 0 < diffCoeff := by positivity
  let c1 : ℝ := Real.sqrt (ε / 6)
  let c2 : ℝ := pa * Real.sqrt (ε / (96 * diffCoeff))
  let c3 : ℝ := qa * Real.sqrt (ε / (96 * diffCoeff))
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  have hc3 : 0 < c3 := by positivity
  obtain ⟨Cp1, hCp1, hp_c1⟩ :=
    exists_sqrt_decay_abs_empProbOne_sub_gt hX hY hindep hident hp0 hpVec0 hc1 a
  obtain ⟨Cq1, hCq1, hq_c1⟩ :=
    exists_sqrt_decay_abs_empProbZero_sub_gt hX hY hindep hident hq0 hqVec0 hc1 a
  obtain ⟨Cl1, hCl1, hl_c1⟩ :=
    exists_sqrt_decay_abs_log_ratio_gt hX hY hindep hident hp0 hq0 hpVec0 hqVec0 hc1 a
  obtain ⟨Cp2, hCp2, hp_c2⟩ :=
    exists_sqrt_decay_abs_empProbOne_sub_gt hX hY hindep hident hp0 hpVec0 hc2 a
  obtain ⟨Cq3, hCq3, hq_c3⟩ :=
    exists_sqrt_decay_abs_empProbZero_sub_gt hX hY hindep hident hq0 hqVec0 hc3 a
  obtain ⟨Cp_half, hCp_half, hp_half⟩ :=
    exists_exp_decay_abs_empProbOne_sub_gt hX hY hindep hident hp0 hpVec0 (half_pos hpa) a
  obtain ⟨Cq_half, hCq_half, hq_half⟩ :=
    exists_exp_decay_abs_empProbZero_sub_gt hX hY hindep hident hq0 hqVec0 (half_pos hqa) a
  obtain ⟨Cp_eighth, hCp_eighth, hp_eighth⟩ :=
    exists_exp_decay_abs_empProbOne_sub_gt hX hY hindep hident hp0 hpVec0
      (show 0 < pa / 8 by positivity) a
  obtain ⟨Cq_eighth, hCq_eighth, hq_eighth⟩ :=
    exists_exp_decay_abs_empProbZero_sub_gt hX hY hindep hident hq0 hqVec0
      (show 0 < qa / 8 by positivity) a
  let C : ℝ := min (min (min Cp1 Cq1) (min Cl1 (min Cp2 Cq3)))
    (min (min Cp_half Cq_half) (min Cp_eighth Cq_eighth))
  have hC : 0 < C :=
    lt_min (lt_min (lt_min hCp1 hCq1) (lt_min hCl1 (lt_min hCp2 hCq3)))
      (lt_min (lt_min hCp_half hCq_half) (lt_min hCp_eighth hCq_eighth))
  have hC_le_Cp1 : C ≤ Cp1 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hC_le_Cq1 : C ≤ Cq1 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hC_le_Cl1 : C ≤ Cl1 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC_le_Cp2 : C ≤ Cp2 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hC_le_Cq3 : C ≤ Cq3 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hC_le_Cp_half : C ≤ Cp_half :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hC_le_Cq_half : C ≤ Cq_half :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hC_le_Cp_eighth : C ≤ Cp_eighth :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC_le_Cq_eighth : C ≤ Cq_eighth :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  clear_value C
  refine ⟨84, by norm_num, C, hC, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have hempty :
        {ω : Ω | ε < |Real.sqrt ((0 : ℕ) : ℝ) *
          (((empProbOne X Y 0 ω a - empProbZero X Y 0 ω a) *
              Real.log (empProbOne X Y 0 ω a / empProbZero X Y 0 ω a) -
            (pa - qa) * Real.log (pa / qa)) -
            ((empProbOne X Y 0 ω a - pa) * klCoeffB (condProbOne X Y P) (condProbZero X Y P) a +
              (empProbZero X Y 0 ω a - qa) *
                klCoeffC (condProbOne X Y P) (condProbZero X Y P) a))|} = ∅ := by
      ext ω; simp [not_lt_of_ge hε.le]
    rw [hempty, measureReal_empty]; positivity
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨Nat.cast_nonneg n, by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn); nlinarith⟩
    have hsq_q : (((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) ^ 2 = (Real.sqrt (n : ℝ))⁻¹ := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
    let E1 : Set Ω := {ω | c1 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ < |empProbOne X Y n ω a - pa|}
    let E2 : Set Ω := {ω | c1 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ < |empProbZero X Y n ω a - qa|}
    let E3 : Set Ω := {ω | c1 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ <
      |Real.log (empProbOne X Y n ω a * qa / (pa * empProbZero X Y n ω a))|}
    let E4 : Set Ω := {ω | c2 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ < |empProbOne X Y n ω a - pa|}
    let E5 : Set Ω := {ω | c3 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ < |empProbZero X Y n ω a - qa|}
    let E6 : Set Ω := {ω | pa / 2 < |empProbOne X Y n ω a - pa|}
    let E7 : Set Ω := {ω | qa / 2 < |empProbZero X Y n ω a - qa|}
    let E8 : Set Ω := {ω | pa / 8 < |empProbOne X Y n ω a - pa|}
    let E9 : Set Ω := {ω | qa / 8 < |empProbZero X Y n ω a - qa|}
    have hsub :
        {ω : Ω | ε < |Real.sqrt (n : ℝ) *
          (((empProbOne X Y n ω a - empProbZero X Y n ω a) *
              Real.log (empProbOne X Y n ω a / empProbZero X Y n ω a) -
            (pa - qa) * Real.log (pa / qa)) -
            ((empProbOne X Y n ω a - pa) * klCoeffB (condProbOne X Y P) (condProbZero X Y P) a +
              (empProbZero X Y n ω a - qa) *
                klCoeffC (condProbOne X Y P) (condProbZero X Y P) a))|} ⊆
          (((E1 ∪ E2) ∪ (E3 ∪ E4)) ∪ ((E5 ∪ E6) ∪ (E7 ∪ (E8 ∪ E9)))) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      by_cases hE1 : ω ∈ E1; · exact Or.inl (Or.inl (Or.inl hE1))
      by_cases hE2 : ω ∈ E2; · exact Or.inl (Or.inl (Or.inr hE2))
      by_cases hE3 : ω ∈ E3; · exact Or.inl (Or.inr (Or.inl hE3))
      by_cases hE4 : ω ∈ E4; · exact Or.inl (Or.inr (Or.inr hE4))
      by_cases hE5 : ω ∈ E5; · exact Or.inr (Or.inl (Or.inl hE5))
      by_cases hE6 : ω ∈ E6; · exact Or.inr (Or.inl (Or.inr hE6))
      by_cases hE7 : ω ∈ E7; · exact Or.inr (Or.inr (Or.inl hE7))
      by_cases hE8 : ω ∈ E8; · exact Or.inr (Or.inr (Or.inr (Or.inl hE8)))
      by_cases hE9 : ω ∈ E9; · exact Or.inr (Or.inr (Or.inr (Or.inr hE9)))
      exfalso
      simp only [E1, E2, E3, E4, E5, E6, E7, E8, E9, Set.mem_ofPred_eq, not_lt]
        at hE1 hE2 hE3 hE4 hE5 hE6 hE7 hE8 hE9
      have htot := coord_nonlinear_rem_le hpa hqa hε hsqrt_pos (by positivity) hsq_q
        (by linarith [(abs_le.1 hE6).1]) (by linarith [(abs_le.1 hE7).1])
        hE8 hE9 hE1 hE2 hE3 hE4 hE5
      rw [hklB, hklC] at htot
      exact not_lt_of_ge htot hω
    have hE1_le : P.real E1 ≤ 6 * Real.exp (-C * Real.sqrt (n : ℝ)) :=
      (hp_c1 n).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hC_le_Cp1) (Real.sqrt_nonneg _)))
        (by norm_num))
    have hE2_le : P.real E2 ≤ 6 * Real.exp (-C * Real.sqrt (n : ℝ)) :=
      (hq_c1 n).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hC_le_Cq1) (Real.sqrt_nonneg _)))
        (by norm_num))
    have hE3_le : P.real E3 ≤ 36 * Real.exp (-C * Real.sqrt (n : ℝ)) :=
      (hl_c1 n).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hC_le_Cl1) (Real.sqrt_nonneg _)))
        (by norm_num))
    have hE4_le : P.real E4 ≤ 6 * Real.exp (-C * Real.sqrt (n : ℝ)) :=
      (hp_c2 n).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hC_le_Cp2) (Real.sqrt_nonneg _)))
        (by norm_num))
    have hE5_le : P.real E5 ≤ 6 * Real.exp (-C * Real.sqrt (n : ℝ)) :=
      (hq_c3 n).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hC_le_Cq3) (Real.sqrt_nonneg _)))
        (by norm_num))
    have hE6_le : P.real E6 ≤ 6 * Real.exp (-C * Real.sqrt (n : ℝ)) :=
      (hp_half n).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ((mul_le_mul_of_nonpos_left hsqrt_le (neg_nonpos.2 hCp_half.le)).trans
          (mul_le_mul_of_nonneg_right (neg_le_neg hC_le_Cp_half) (Real.sqrt_nonneg _))))
        (by norm_num))
    have hE7_le : P.real E7 ≤ 6 * Real.exp (-C * Real.sqrt (n : ℝ)) :=
      (hq_half n).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ((mul_le_mul_of_nonpos_left hsqrt_le (neg_nonpos.2 hCq_half.le)).trans
          (mul_le_mul_of_nonneg_right (neg_le_neg hC_le_Cq_half) (Real.sqrt_nonneg _))))
        (by norm_num))
    have hE8_le : P.real E8 ≤ 6 * Real.exp (-C * Real.sqrt (n : ℝ)) :=
      (hp_eighth n).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ((mul_le_mul_of_nonpos_left hsqrt_le (neg_nonpos.2 hCp_eighth.le)).trans
          (mul_le_mul_of_nonneg_right (neg_le_neg hC_le_Cp_eighth) (Real.sqrt_nonneg _))))
        (by norm_num))
    have hE9_le : P.real E9 ≤ 6 * Real.exp (-C * Real.sqrt (n : ℝ)) :=
      (hq_eighth n).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ((mul_le_mul_of_nonpos_left hsqrt_le (neg_nonpos.2 hCq_eighth.le)).trans
          (mul_le_mul_of_nonneg_right (neg_le_neg hC_le_Cq_eighth) (Real.sqrt_nonneg _))))
        (by norm_num))
    calc
      P.real {ω | ε < |Real.sqrt (n : ℝ) *
          (((empProbOne X Y n ω a - empProbZero X Y n ω a) *
              Real.log (empProbOne X Y n ω a / empProbZero X Y n ω a) -
            (pa - qa) * Real.log (pa / qa)) -
            ((empProbOne X Y n ω a - pa) * klCoeffB (condProbOne X Y P) (condProbZero X Y P) a +
              (empProbZero X Y n ω a - qa) *
                klCoeffC (condProbOne X Y P) (condProbZero X Y P) a))|}
        ≤ P.real (((E1 ∪ E2) ∪ (E3 ∪ E4)) ∪ ((E5 ∪ E6) ∪ (E7 ∪ (E8 ∪ E9)))) :=
          measureReal_mono hsub
      _ ≤ P.real ((E1 ∪ E2) ∪ (E3 ∪ E4)) + P.real ((E5 ∪ E6) ∪ (E7 ∪ (E8 ∪ E9))) :=
          measureReal_union_le _ _
      _ ≤ (P.real (E1 ∪ E2) + P.real (E3 ∪ E4)) +
            (P.real (E5 ∪ E6) + P.real (E7 ∪ (E8 ∪ E9))) :=
          add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
      _ ≤ ((P.real E1 + P.real E2) + (P.real E3 + P.real E4)) +
            ((P.real E5 + P.real E6) + (P.real E7 + (P.real E8 + P.real E9))) :=
          add_le_add (add_le_add (measureReal_union_le E1 E2) (measureReal_union_le E3 E4))
            (add_le_add (measureReal_union_le E5 E6)
              ((measureReal_union_le E7 (E8 ∪ E9)).trans
                (add_le_add (le_refl (P.real E7)) (measureReal_union_le E8 E9))))
      _ ≤ ((6 * Real.exp (-C * Real.sqrt (n : ℝ)) + 6 * Real.exp (-C * Real.sqrt (n : ℝ))) +
            (36 * Real.exp (-C * Real.sqrt (n : ℝ)) + 6 * Real.exp (-C * Real.sqrt (n : ℝ)))) +
          ((6 * Real.exp (-C * Real.sqrt (n : ℝ)) + 6 * Real.exp (-C * Real.sqrt (n : ℝ))) +
            (6 * Real.exp (-C * Real.sqrt (n : ℝ)) +
              (6 * Real.exp (-C * Real.sqrt (n : ℝ)) + 6 * Real.exp (-C * Real.sqrt (n : ℝ))))) :=
          add_le_add (add_le_add (add_le_add hE1_le hE2_le) (add_le_add hE3_le hE4_le))
            (add_le_add (add_le_add hE5_le hE6_le) (add_le_add hE7_le (add_le_add hE8_le hE9_le)))
      _ = 84 * Real.exp (-C * Real.sqrt (n : ℝ)) := by ring

end Coupling

private lemma exists_sqrt_decay_finset_sum_main {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) (f : ι → ℕ → Ω → ℝ)
    (hf : ∀ a ∈ s, ∀ ε > 0, ∃ C₁ > 0, ∃ C > 0, ∀ n : ℕ,
      P.real {ω | ε < |f a n ω|} ≤ C₁ * Real.exp (-C * Real.sqrt (n : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C > 0, ∀ n : ℕ,
      P.real {ω | ε < |∑ a ∈ s, f a n ω|} ≤ C₁ * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n ↦ ?_⟩
    have hempty : {ω : Ω | ε < |∑ a ∈ (∅ : Finset ι), f a n ω|} = ∅ := by
      ext ω; simp [not_lt_of_ge hε.le]
    rw [hempty, measureReal_empty]; positivity
  | @insert a s ha ih =>
    obtain ⟨C1a, hC1a, Ca, hCa, hbound_a⟩ := hf a (Finset.mem_insert_self a s) (ε / 2) (half_pos hε)
    obtain ⟨C1s, hC1s, Cs, hCs, hbound_s⟩ :=
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) (half_pos hε)
    refine ⟨C1a + C1s, add_pos hC1a hC1s, min Ca Cs, lt_min hCa hCs, fun n ↦ ?_⟩
    have hsub : {ω : Ω | ε < |∑ b ∈ insert a s, f b n ω|} ⊆
        {ω | ε / 2 < |f a n ω|} ∪ {ω | ε / 2 < |∑ b ∈ s, f b n ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_insert ha] at hω ⊢
      by_contra! hnot
      linarith [abs_add_le (f a n ω) (∑ b ∈ s, f b n ω)]
    have e1 : Real.exp (-Ca * Real.sqrt (n : ℝ)) ≤
        Real.exp (-min Ca Cs * Real.sqrt (n : ℝ)) := by
      refine Real.exp_le_exp.2 ?_; nlinarith [min_le_left Ca Cs, Real.sqrt_nonneg (n : ℝ)]
    have e2 : Real.exp (-Cs * Real.sqrt (n : ℝ)) ≤
        Real.exp (-min Ca Cs * Real.sqrt (n : ℝ)) := by
      refine Real.exp_le_exp.2 ?_; nlinarith [min_le_right Ca Cs, Real.sqrt_nonneg (n : ℝ)]
    calc
      P.real {ω | ε < |∑ b ∈ insert a s, f b n ω|}
        ≤ P.real ({ω | ε / 2 < |f a n ω|} ∪ {ω | ε / 2 < |∑ b ∈ s, f b n ω|}) :=
          measureReal_mono hsub
      _ ≤ P.real {ω | ε / 2 < |f a n ω|} + P.real {ω | ε / 2 < |∑ b ∈ s, f b n ω|} :=
          measureReal_union_le _ _
      _ ≤ C1a * Real.exp (-Ca * Real.sqrt (n : ℝ)) + C1s * Real.exp (-Cs * Real.sqrt (n : ℝ)) :=
          add_le_add (hbound_a n) (hbound_s n)
      _ ≤ C1a * Real.exp (-min Ca Cs * Real.sqrt (n : ℝ)) +
            C1s * Real.exp (-min Ca Cs * Real.sqrt (n : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 hC1a.le) (mul_le_mul_of_nonneg_left e2 hC1s.le)
      _ = (C1a + C1s) * Real.exp (-min Ca Cs * Real.sqrt (n : ℝ)) := by ring

/-- **Key sub-exponential coupling bound of `arXiv:2401.16524v1` (Section 2, eq. after `27.11.8`)**:
for any `ε > 0`, there exist constants `C₁ > 0` and `C > 0` such that for all `n`,
$\mathbf{P}(|\sqrt{n}\eta_n - \xi_n| > \varepsilon) \le C_1 \exp(-C\sqrt{n})$, where
$\xi_n = \text{linWeightedSum}(X, Y, P, b, c, n)$. -/
theorem exists_sqrt_decay_symKLError_sub_lin {Ω α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hq0 : 0 < probZero Y P)
    (hpVec0 : ∀ a, 0 < condProbOne X Y P a) (hqVec0 : ∀ a, 0 < condProbZero X Y P a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C > 0, ∀ n : ℕ,
      P.real {ω | ε < |Real.sqrt (n : ℝ) * symKLError X Y P n ω -
        linWeightedSum X Y P
          (klCoeffB (condProbOne X Y P) (condProbZero X Y P))
          (klCoeffC (condProbOne X Y P) (condProbZero X Y P)) n ω|} ≤
        C₁ * Real.exp (-C * Real.sqrt (n : ℝ)) := by
  let b := klCoeffB (condProbOne X Y P) (condProbZero X Y P)
  let c := klCoeffC (condProbOne X Y P) (condProbZero X Y P)
  let f : α → ℕ → Ω → ℝ := fun a n ω ↦
    Real.sqrt (n : ℝ) *
      (((empProbOne X Y n ω a - empProbZero X Y n ω a) *
          Real.log (empProbOne X Y n ω a / empProbZero X Y n ω a) -
        (condProbOne X Y P a - condProbZero X Y P a) *
          Real.log (condProbOne X Y P a / condProbZero X Y P a)) -
        ((empProbOne X Y n ω a - condProbOne X Y P a) * b a +
          (empProbZero X Y n ω a - condProbZero X Y P a) * c a))
  obtain ⟨C1a, hC1a, Ca, hCa, hsum_nonlin⟩ :=
    exists_sqrt_decay_finset_sum_main Finset.univ f
      (fun a _ δ hδ ↦ exists_sqrt_decay_coord_nonlinear_rem hX hY hindep hident
        hp0 hq0 hpVec0 hqVec0 hδ a) (half_pos hε)
  obtain ⟨C1b, hC1b, Cb, hCb, hlin_err⟩ :=
    exists_sqrt_decay_linWeightedSum_sub hX hY hindep hident hp0 hq0 hpVec0 hqVec0 b c (half_pos hε)
  refine ⟨C1a + C1b, add_pos hC1a hC1b, min Ca Cb, lt_min hCa hCb, fun n ↦ ?_⟩
  have hsplit_eq : ∀ ω,
      Real.sqrt (n : ℝ) * symKLError X Y P n ω - linWeightedSum X Y P b c n ω =
        (∑ a : α, f a n ω) +
          (Real.sqrt (n : ℝ) *
            ∑ a : α, ((empProbOne X Y n ω a - condProbOne X Y P a) * b a +
              (empProbZero X Y n ω a - condProbZero X Y P a) * c a) -
            linWeightedSum X Y P b c n ω) := fun ω ↦ by
    simp only [f, symKLError_def, symKLEstimator_def, symKLDivVec_def, mul_sub, Finset.mul_sum]
    have hsum_all :
        (∑ a : α, Real.sqrt (n : ℝ) *
          ((empProbOne X Y n ω a - empProbZero X Y n ω a) *
            Real.log (empProbOne X Y n ω a / empProbZero X Y n ω a))) -
        (∑ a : α, Real.sqrt (n : ℝ) *
          ((condProbOne X Y P a - condProbZero X Y P a) *
            Real.log (condProbOne X Y P a / condProbZero X Y P a))) =
        (∑ a : α, (Real.sqrt (n : ℝ) *
          ((empProbOne X Y n ω a - empProbZero X Y n ω a) *
            Real.log (empProbOne X Y n ω a / empProbZero X Y n ω a)) -
          Real.sqrt (n : ℝ) *
          ((condProbOne X Y P a - condProbZero X Y P a) *
            Real.log (condProbOne X Y P a / condProbZero X Y P a)) -
          Real.sqrt (n : ℝ) *
          ((empProbOne X Y n ω a - condProbOne X Y P a) * b a +
            (empProbZero X Y n ω a - condProbZero X Y P a) * c a))) +
        (∑ a : α, Real.sqrt (n : ℝ) *
          ((empProbOne X Y n ω a - condProbOne X Y P a) * b a +
            (empProbZero X Y n ω a - condProbZero X Y P a) * c a)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    linarith [hsum_all]
  have hsub :
      {ω : Ω | ε < |Real.sqrt (n : ℝ) * symKLError X Y P n ω - linWeightedSum X Y P b c n ω|} ⊆
        {ω | ε / 2 < |∑ a : α, f a n ω|} ∪
          {ω | ε / 2 < |Real.sqrt (n : ℝ) *
            ∑ a : α, ((empProbOne X Y n ω a - condProbOne X Y P a) * b a +
              (empProbZero X Y n ω a - condProbZero X Y P a) * c a) -
            linWeightedSum X Y P b c n ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, hsplit_eq] at hω ⊢
    by_contra! hnot
    linarith [abs_add_le (∑ a : α, f a n ω)
      (Real.sqrt (n : ℝ) *
        ∑ a : α, ((empProbOne X Y n ω a - condProbOne X Y P a) * b a +
          (empProbZero X Y n ω a - condProbZero X Y P a) * c a) -
        linWeightedSum X Y P b c n ω)]
  have ea : Real.exp (-Ca * Real.sqrt (n : ℝ)) ≤
      Real.exp (-min Ca Cb * Real.sqrt (n : ℝ)) := by
    refine Real.exp_le_exp.2 ?_; nlinarith [min_le_left Ca Cb, Real.sqrt_nonneg (n : ℝ)]
  have eb : Real.exp (-Cb * Real.sqrt (n : ℝ)) ≤
      Real.exp (-min Ca Cb * Real.sqrt (n : ℝ)) := by
    refine Real.exp_le_exp.2 ?_; nlinarith [min_le_right Ca Cb, Real.sqrt_nonneg (n : ℝ)]
  calc
    P.real {ω | ε < |Real.sqrt (n : ℝ) * symKLError X Y P n ω - linWeightedSum X Y P b c n ω|}
      ≤ P.real _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ C1a * Real.exp (-Ca * Real.sqrt (n : ℝ)) + C1b * Real.exp (-Cb * Real.sqrt (n : ℝ)) :=
        add_le_add (hsum_nonlin n) (hlin_err n)
    _ ≤ (C1a + C1b) * Real.exp (-min Ca Cb * Real.sqrt (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left ea hC1a.le
        have := mul_le_mul_of_nonneg_left eb hC1b.le
        linarith

/-- **Theorem 2 (, Central Limit Theorem) of `arXiv:2401.16524v1`**: under i.i.d.
sampling with strictly positive group probabilities (`0 < probOne Y P`, `0 < probZero Y P`) and
strictly positive conditional cell probabilities (`0 < condProbOne X Y P a`,
`0 < condProbZero X Y P a`), the normalized symmetric KL divergence estimation error
$\sqrt{n}\eta_n$ converges in distribution to a centered Gaussian law $\mathcal{N}(0, \sigma^2)$
with variance $\sigma^2 = \text{klAsympVar}(X, Y, P)$. -/
theorem theorem_two_clt {Ω α Ω' : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → α} {Y : ℕ → Ω → Fin 2} {Z : Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hp0 : 0 < probOne Y P) (hq0 : 0 < probZero Y P)
    (hpVec0 : ∀ a, 0 < condProbOne X Y P a) (hqVec0 : ∀ a, 0 < condProbZero X Y P a)
    (hZ : HasLaw Z (gaussianReal 0 ⟨klAsympVar X Y P, klAsympVar_nonneg X Y P⟩) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) ↦ Real.sqrt (n : ℝ) * symKLError X Y P n ω)
      atTop Z (fun _ ↦ P) P' := by
  let b := klCoeffB (condProbOne X Y P) (condProbZero X Y P)
  let c := klCoeffC (condProbOne X Y P) (condProbZero X Y P)
  have hvar_eq :
      gaussianReal 0 Var[linWeightedScore X Y P b c 0; P].toNNReal =
      gaussianReal 0 ⟨klAsympVar X Y P, klAsympVar_nonneg X Y P⟩ := by
    congr 1
    ext
    simp only [Real.coe_toNNReal',
      variance_linWeightedScore_eq_linAsympVar (hX 0) (hY 0) hp0 hq0 b c]
    exact max_eq_left (linAsympVar_nonneg X Y P _ _)
  have hclt_base := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := linWeightedScore X Y P b c) (P := P) (P' := P') (Y := Z)
    (hvar_eq ▸ hZ)
    (memLp_two_linWeightedScore (hX 0) (hY 0) b c)
    (iIndepFun_linWeightedScore hindep b c)
    (identDistrib_linWeightedScore hident b c)
  have hclt_lin : TendstoInDistribution (linWeightedSum X Y P b c) atTop Z (fun _ ↦ P) P' := by
    have hfun : (fun (n : ℕ) (ω : Ω) ↦
        (Real.sqrt (n : ℝ))⁻¹ *
          (∑ k ∈ Finset.range n, linWeightedScore X Y P b c k ω -
            (n : ℝ) * ∫ x, linWeightedScore X Y P b c 0 x ∂P)) =
        linWeightedSum X Y P b c := by
      ext n ω
      rw [linWeightedSum_def, integral_linWeightedScore_eq_zero (hX 0) (hY 0) hp0 hq0 b c,
        mul_zero, sub_zero]
    rwa [hfun] at hclt_base
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_lin
    (fun (n : ℕ) ↦ (measurable_const.mul (measurable_symKLError hX hY P n)).aemeasurable)
    fun ε hε ↦ ?_
  obtain ⟨C₁, hC₁, C, hC, hdecay⟩ :=
    exists_sqrt_decay_symKLError_sub_lin hX hY hindep hident hp0 hq0 hpVec0 hqVec0 (half_pos hε)
  have hzero : Tendsto (fun n : ℕ ↦ C₁ * Real.exp (-C * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    have hsqrt_tendsto : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hmul_tendsto : Tendsto (fun n : ℕ ↦ C * Real.sqrt (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hC hsqrt_tendsto
    have hexp_tendsto : Tendsto (fun n : ℕ ↦ Real.exp (-C * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(C * Real.sqrt (n : ℝ)))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul_tendsto
      simpa [neg_mul] using h1
    simpa using hexp_tendsto.const_mul C₁
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hzero
  refine (measureReal_mono ?_).trans (hdecay n)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  exact lt_of_lt_of_le (half_lt_self hε) hω

/-- Specialization of Theorem 2 to the canonical two-group product probability
space `twoGroupMeasure`. -/
theorem theorem_two_clt_twoGroup {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {pVec qVec : α → ℝ} (hpVec0 : ∀ a, 0 < pVec a) (hpVec1 : ∑ a, pVec a = 1)
    (hqVec0 : ∀ a, 0 < qVec a) (hqVec1 : ∑ a, qVec a = 1) :
    let P := twoGroupMeasure hp0 hp1 (fun a ↦ (hpVec0 a).le) hpVec1
      (fun a ↦ (hqVec0 a).le) hqVec1
    let v : ℝ≥0 := ⟨klAsympVar twoGroupX twoGroupY P, klAsympVar_nonneg twoGroupX twoGroupY P⟩
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → α × Fin 2) ↦ Real.sqrt (n : ℝ) * symKLError twoGroupX twoGroupY P n ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
  intro P v
  dsimp only [P]
  refine theorem_two_clt measurable_twoGroupX measurable_twoGroupY
    (iIndepFun_twoGroup hp0 hp1 (fun a ↦ (hpVec0 a).le) hpVec1 (fun a ↦ (hqVec0 a).le) hqVec1)
    (identDistrib_twoGroup hp0 hp1 (fun a ↦ (hpVec0 a).le) hpVec1 (fun a ↦ (hqVec0 a).le) hqVec1)
    (by simp [hp0]) (by simp [sub_pos.2 hp1])
    (fun a ↦ by simp [hpVec0 a]) (fun a ↦ by simp [hqVec0 a])
    ⟨aemeasurable_id, Measure.map_id⟩

/-- **Joint intended-domain non-vacuity witness** for Theorem 1 and Theorem 2: on `Fin 2` with
`p = 1 / 3`, `pVec = ![1 / 4, 3 / 4]`, and
`qVec = ![3 / 4, 1 / 4]`, all standing assumptions hold, the limiting Gaussian variance
`klAsympVar` is strictly positive, the plug-in estimator error converges to `0` almost surely,
and $\sqrt{n}\eta_n$ converges in distribution to `gaussianReal 0 v`. -/
theorem exists_nondegenerate_twoGroup_clt :
    let p : ℝ := 1 / 3
    let pVec : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let qVec : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let P := twoGroupMeasure (p := 1 / 3) (pVec := ![1 / 4, 3 / 4]) (qVec := ![3 / 4, 1 / 4])
      (by norm_num) (by norm_num) (fun a ↦ by fin_cases a <;> norm_num)
      (by simp [Fin.sum_univ_two]; norm_num) (fun a ↦ by fin_cases a <;> norm_num)
      (by simp [Fin.sum_univ_two]; norm_num)
    let v : ℝ≥0 := ⟨klAsympVar twoGroupX twoGroupY P, klAsympVar_nonneg twoGroupX twoGroupY P⟩
    (0 < p ∧ p < 1) ∧ (∀ a, 0 < pVec a) ∧ ∑ a, pVec a = 1 ∧
      (∀ a, 0 < qVec a) ∧ ∑ a, qVec a = 1 ∧
      0 < (v : ℝ) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ symKLError twoGroupX twoGroupY P n ω) atTop (𝓝 0)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → Fin 2 × Fin 2) ↦
          Real.sqrt (n : ℝ) * symKLError twoGroupX twoGroupY P n ω)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
  intro p pVec qVec P v
  refine ⟨⟨by norm_num, by norm_num⟩,
    fun a ↦ by dsimp only [pVec]; fin_cases a <;> norm_num,
    by dsimp only [pVec]; simp [Fin.sum_univ_two]; norm_num,
    fun a ↦ by dsimp only [qVec]; fin_cases a <;> norm_num,
    by dsimp only [qVec]; simp [Fin.sum_univ_two]; norm_num,
    ?_,
    theorem_one_lln_twoGroup (α := Fin 2)
      (show (0 : ℝ) < 1 / 3 by norm_num) (show (1 / 3 : ℝ) < 1 by norm_num)
      (fun a : Fin 2 ↦ by fin_cases a <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
      (fun a : Fin 2 ↦ by fin_cases a <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num),
    theorem_two_clt_twoGroup (α := Fin 2)
      (show (0 : ℝ) < 1 / 3 by norm_num) (show (1 / 3 : ℝ) < 1 by norm_num)
      (fun a : Fin 2 ↦ by fin_cases a <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
      (fun a : Fin 2 ↦ by fin_cases a <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)⟩
  have hmap : P.map (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω 0) =
      (twoGroupPMF (p := 1 / 3) (pVec := ![1 / 4, 3 / 4]) (qVec := ![3 / 4, 1 / 4])
        (by norm_num) (by norm_num) (fun a ↦ by fin_cases a <;> norm_num)
        (by simp [Fin.sum_univ_two]; norm_num) (fun a ↦ by fin_cases a <;> norm_num)
        (by simp [Fin.sum_univ_two]; norm_num)).toMeasure := by
    dsimp only [P]; rw [twoGroupMeasure_def, Measure.infinitePi_map_eval]
  let g : Fin 2 × Fin 2 → ℝ := fun z ↦
    (∑ a : Fin 2,
      ((1 / (1 / 3 : ℝ)) * (((if z.1 = a ∧ z.2 = 1 then (1 : ℝ) else 0) -
          (1 / 3) * (![1 / 4, 3 / 4] : Fin 2 → ℝ) a) -
        (![1 / 4, 3 / 4] : Fin 2 → ℝ) a * ((if z.2 = 1 then (1 : ℝ) else 0) - 1 / 3)) *
        klCoeffB (![1 / 4, 3 / 4] : Fin 2 → ℝ) ![3 / 4, 1 / 4] a +
      (1 / (1 - (1 / 3 : ℝ))) * (((if z.1 = a ∧ z.2 = 0 then (1 : ℝ) else 0) -
          (1 - 1 / 3) * (![3 / 4, 1 / 4] : Fin 2 → ℝ) a) -
        (![3 / 4, 1 / 4] : Fin 2 → ℝ) a * ((if z.2 = 0 then (1 : ℝ) else 0) - (1 - 1 / 3))) *
        klCoeffC (![1 / 4, 3 / 4] : Fin 2 → ℝ) ![3 / 4, 1 / 4] a)) ^ 2
  have hint : Integrable g
      ((twoGroupPMF (p := 1 / 3) (pVec := ![1 / 4, 3 / 4]) (qVec := ![3 / 4, 1 / 4])
        (by norm_num) (by norm_num) (fun a ↦ by fin_cases a <;> norm_num)
        (by simp [Fin.sum_univ_two]; norm_num) (fun a ↦ by fin_cases a <;> norm_num)
        (by simp [Fin.sum_univ_two]; norm_num)).toMeasure) := Integrable.of_finite
  have hcp1 : condProbOne twoGroupX twoGroupY P = ![1 / 4, 3 / 4] :=
    funext fun a ↦ condProbOne_twoGroup _ _ _ _ _ _ a
  have hcp0 : condProbZero twoGroupX twoGroupY P = ![3 / 4, 1 / 4] :=
    funext fun a ↦ condProbZero_twoGroup _ _ _ _ _ _ a
  have hv_eq : (v : ℝ) = ∫ ω, g (ω 0) ∂P := by
    change klAsympVar twoGroupX twoGroupY P = ∫ ω, g (ω 0) ∂P
    rw [klAsympVar_def, linAsympVar_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    refine congrArg (· ^ 2) ?_
    rw [linWeightedScore_def, hcp1, hcp0]
    dsimp only [P]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [linScoreOne_def, linScoreZero_def]
    simp only [condProbOne_twoGroup, condProbZero_twoGroup, probOne_twoGroup,
      probZero_twoGroup, twoGroupX_apply, twoGroupY_apply, Set.indicator_apply,
      Set.mem_ofPred_eq, Pi.one_apply]
  rw [hv_eq, ← integral_map (measurable_pi_apply 0).aemeasurable (hmap ▸ hint.aestronglyMeasurable),
    hmap, integral_fintype hint, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  simp only [smul_eq_mul, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    twoGroupPMF_apply, g, Fin.sum_univ_two, klCoeffB_def, klCoeffC_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hlog13 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  norm_num [ENNReal.toReal_ofReal]
  rw [hlog13]
  have hval :
      1 / 2 * (3 / 8 * (1 + Real.log 3 - 1 / 3) + -(3 / 8 * (1 + -Real.log 3 - 3))) ^ 2 +
        1 / 12 * (9 / 4 * (1 + -Real.log 3 - 3) + -(9 / 4 * (1 + Real.log 3 - 1 / 3))) ^ 2 +
      (1 / 6 * (-(9 / 8 * (1 + Real.log 3 - 1 / 3)) + 9 / 8 * (1 + -Real.log 3 - 3)) ^ 2 +
        1 / 4 * (-(3 / 4 * (1 + -Real.log 3 - 3)) + 3 / 4 * (1 + Real.log 3 - 1 / 3)) ^ 2) =
      6 + 9 * Real.log 3 + (27 / 8) * Real.log 3 ^ 2 := by ring
  rw [hval]
  positivity

end CentralLimitTheorem

end Papers.arxiv_2401_16524

