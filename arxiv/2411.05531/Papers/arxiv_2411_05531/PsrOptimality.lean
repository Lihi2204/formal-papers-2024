module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenghong Bian, Kaitao Meng, Huihui Wu,
   Yumeng Zhang, Deniz Gunduz, "CRC-Assisted Channel Codes for Integrated Passive Sensing and
   Communications", arXiv:2411.05531 (v1), https://arxiv.org/abs/2411.05531v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_05531/README.md.
-/

public import Papers.arxiv_2411_05531.PsrModel

import Mathlib.Analysis.Complex.Norm
import Mathlib.Probability.Independence.Integration

/-!
# Optimality of Zero Data Substitution for Delay-Doppler PSR (Proposition 1)

Formalizes Proposition 1 (`pro:pro1`) and its Appendix A expectation derivation (`sec:APPA`) from
Bian, Meng, Wu, Zhang, and Gündüz, *CRC-Assisted Channel Codes for Integrated Passive Sensing and
Communications* (`arXiv:2411.05531v1`).

## Main declarations

* `Papers.arxiv_2411_05531.expected_matchedFilter_norm_sq`: closed form of
  $\mathbb{E}[|r_{n_g, v}|^2] = \mathbb{E}[O_{n_g, v}] + \sigma^2 (M - 1) N +
  (\sigma^2 + \mathbb{E}[|a|^2]) \sum_n \mathbb{E}[|u_n|^2]$ (Eqs. `equ:E_r_nv` and `equ:term1`).
* `Papers.arxiv_2411_05531.psr_exact_formula`: exact repaired PSR formula with coefficient
  $-(N_G M - 2)$ on both the noise and substitution-energy terms (`main.tex:1146-1147`).
* `Papers.arxiv_2411_05531.psr_optimal_zero`, `psr_strictly_optimal_zero`: Proposition 1 —
  $\bm{u} = \bm{0}_N$ maximizes PSR over all randomly chosen substitution vectors (for $N_G \ge 1$
  and even $M \ge 2$), and uniquely maximizes PSR (a.e.) whenever $N_G M \ge 3$ and
  $\sigma^2 + \mathbb{E}[|a|^2] > 0$.
* `Papers.arxiv_2411_05531.psr_exact_formula_at`, `psr_optimal_zero_at`: general single-target
  $(n_0, v_0)$ extensions proved via the exact phase-shift reduction (`main.tex:1049`).

## Source correspondence

* Section III.C (`pro:pro1`, `main.tex:511-518`): Proposition 1.
* Appendix A (`sec:APPA`, `main.tex:1041-1149`): Eqs. `equ:E_r_nv`, `equ:term1`, and the final
  PSR display (`main.tex:1146-1147`).

## Formalization Notes

* Appendix A (`main.tex:1146-1147`) prints coefficient $-(N_G M - 1)$ instead of $-(N_G M - 2)$
  on both $(M - 1) N \sigma^2$ and $(\sigma^2 + |a|^2) \sum_n \mathbb{E}[|u_n|^2]$ (omitting the
  $+1$ contribution from $|r_{0, 0}|^2$). Repaired in `psr_exact_formula` and disproved in
  `Witnesses.lean` (`psr_appendix_formula_counterexample`); Proposition 1 holds for all $N_G \ge 1$
  and even $M \ge 2$.
* Appendix A (`equ:sum_smk`, `main.tex:1094-1100`) states $\mathbb{E}[S_{n, m} S^*_{n', m'}] = 0$
  for all $m \neq m'$, which fails for pilot symbols $X_{n, m} = 1$ (`sum_smk_pilot_counterexample`
  in `Witnesses.lean`). Off-diagonal terms still vanish against AWGN covariance, so `equ:E_r_nv`
  holds verbatim.
-/

public section

namespace Papers.arxiv_2411_05531

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

private lemma complex_norm_sq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact (Complex.ofReal_re _).symm

private lemma integral_re_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f μ) :
    ∫ ω, (f ω).re ∂μ = (∫ ω, f ω ∂μ).re :=
  Complex.reCLM.integral_comp_comm hf

private lemma integrable_conj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f μ) :
    Integrable (fun ω ↦ conj (f ω)) μ :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

private lemma integral_conj_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f μ) :
    ∫ ω, conj (f ω) ∂μ = conj (∫ ω, f ω ∂μ) :=
  Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hf

private lemma integrable_re {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f μ) :
    Integrable (fun ω ↦ (f ω).re) μ :=
  Complex.reCLM.integrable_comp hf

private lemma integral_ofReal_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∫ ω, ((f ω : ℝ) : ℂ) ∂μ = ((∫ ω, f ω ∂μ : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

/-- Core Appendix A computation: under all standing independence, moment, and integrability
hypotheses, `|r_{n_g, v}|^2` is integrable and satisfies the exact expectation identity
$\mathbb{E}[|r_{n_g, v}|^2] = \mathbb{E}[O_{n_g, v}] + \sigma^2 (M - 1) N +
(\sigma^2 + \mathbb{E}[|a|^2]) \sum_n \mathbb{E}[|u_n|^2]$. -/
private theorem integrable_and_expected_matchedFilter_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N M : ℕ}
    (m_star : Fin M) (σ : ℝ)
    (a : Ω → ℂ) (X W : Fin N → Fin M → Ω → ℂ) (u : Fin N → Ω → ℂ)
    (ha_meas : Measurable a)
    (hX_meas : ∀ n m, Measurable (X n m))
    (hW_meas : ∀ n m, Measurable (W n m))
    (hu_meas : ∀ n, Measurable (u n))
    (ha_sq_int : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ)
    (hX_sq_int : ∀ n m, Integrable (fun ω ↦ ‖X n m ω‖ ^ 2) μ)
    (hW_int : ∀ n m, Integrable (W n m) μ)
    (hW_prod_int : ∀ n n' m m', Integrable (fun ω ↦ W n m ω * conj (W n' m' ω)) μ)
    (hu_sq_int : ∀ n, Integrable (fun ω ↦ ‖u n ω‖ ^ 2) μ)
    (hu_prod_int : ∀ n n', Integrable (fun ω ↦ conj (u n ω) * u n' ω) μ)
    (hXm_int : ∀ n, Integrable (X n m_star) μ)
    (hXm_prod_int : ∀ n n', Integrable (fun ω ↦ X n m_star ω * conj (X n' m_star ω)) μ)
    (hO_int : ∀ n_g v, Integrable (fun ω ↦
      knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star n_g v) μ)
    (hax_int : ∀ n m n' m', Integrable (fun ω ↦
      a ω * X n m ω * conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (hS_prod_int : ∀ n n' m m', Integrable (fun ω ↦
      conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (haxu_int : ∀ n m n', m ≠ m_star → Integrable (fun ω ↦
      ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * u n' ω) μ)
    (hW_indep : IndepFun (fun ω (p : Fin N × Fin M) ↦ W p.1 p.2 ω)
      (fun ω ↦ (a ω, (fun (p : Fin N × Fin M) ↦ X p.1 p.2 ω), (fun n ↦ u n ω))) μ)
    (hXm_indep : IndepFun (fun ω (n : Fin N) ↦ X n m_star ω)
      (fun ω ↦ (a ω,
        (fun (p : Fin N × {m : Fin M // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
        (fun n ↦ u n ω))) μ)
    (ha_indep_u : IndepFun a (fun ω (n : Fin N) ↦ u n ω) μ)
    (hW_mean : ∀ n m, ∫ ω, W n m ω ∂μ = 0)
    (hW_cov : ∀ n n' m m',
      ∫ ω, W n m ω * conj (W n' m' ω) ∂μ =
        if n = n' ∧ m = m' then ((σ ^ 2 : ℝ) : ℂ) else 0)
    (hX_power : ∀ n m, m ≠ m_star → ∫ ω, ‖X n m ω‖ ^ 2 ∂μ = 1)
    (hXm_mean : ∀ n, ∫ ω, X n m_star ω ∂μ = 0)
    (hXm_cov : ∀ n n',
      ∫ ω, X n m_star ω * conj (X n' m_star ω) ∂μ = if n = n' then 1 else 0)
    (n_g v : ℤ) :
    Integrable (fun ω ↦ ‖matchedFilterOutput
      (singleTargetReceived 0 0 (a ω) (fun n m ↦ X n m ω) (fun n m ↦ W n m ω))
      (substitutedRef (fun n m ↦ X n m ω) (fun n ↦ u n ω) m_star) n_g v‖ ^ 2) μ ∧
    ∫ ω, ‖matchedFilterOutput
      (singleTargetReceived 0 0 (a ω) (fun n m ↦ X n m ω) (fun n m ↦ W n m ω))
      (substitutedRef (fun n m ↦ X n m ω) (fun n ↦ u n ω) m_star) n_g v‖ ^ 2 ∂μ =
    (∫ ω, knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star n_g v ∂μ) +
      σ ^ 2 * ((M - 1 : ℕ) : ℝ) * (N : ℝ) +
      (σ ^ 2 + ∫ ω, ‖a ω‖ ^ 2 ∂μ) * ∑ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ := by
  let S : Fin N → Fin M → Ω → ℂ := fun n m ω ↦
    substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m
  have hS_meas : ∀ n m, Measurable (S n m) := by
    intro n m
    by_cases hm : m = m_star
    · subst hm; simpa [S] using hu_meas n
    · simpa [S, substitutedRef_ne _ _ hm] using hX_meas n m
  have hS_from_tuple : ∀ n m, ∃ g :
      (ℂ × (Fin N × Fin M → ℂ) × (Fin N → ℂ)) → ℂ,
      Measurable g ∧ ∀ ω, S n m ω = g (a ω, (fun p ↦ X p.1 p.2 ω), (fun k ↦ u k ω)) := by
    intro n m
    by_cases hm : m = m_star
    · subst hm
      refine ⟨fun t ↦ t.2.2 n, (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd),
        fun ω ↦ by simp [S]⟩
    · refine ⟨fun t ↦ t.2.1 (n, m),
        (measurable_pi_apply (n, m)).comp (measurable_fst.comp measurable_snd),
        fun ω ↦ by simp [S, substitutedRef_ne _ _ hm]⟩
  -- Independence projections reused across integrability and expectation steps.
  have hind_sn : ∀ m m' n n',
      IndepFun (fun ω ↦ conj (W n' m' ω))
        (fun ω ↦ a ω * X n m ω * conj (S n m ω) * S n' m' ω) μ := by
    intro m m' n n'
    obtain ⟨g1, hg1m, hg1⟩ := hS_from_tuple n m
    obtain ⟨g2, hg2m, hg2⟩ := hS_from_tuple n' m'
    have hfWm : Measurable (fun w : Fin N × Fin M → ℂ ↦ conj (w (n', m'))) :=
      Complex.continuous_conj.measurable.comp (measurable_pi_apply (n', m'))
    have hfRm : Measurable (fun t : ℂ × (Fin N × Fin M → ℂ) × (Fin N → ℂ) ↦
        t.1 * t.2.1 (n, m) * conj (g1 t) * g2 t) := by
      have h1 : Measurable (fun t : ℂ × (Fin N × Fin M → ℂ) × (Fin N → ℂ) ↦ t.1) := measurable_fst
      have h2 : Measurable (fun t : ℂ × (Fin N × Fin M → ℂ) × (Fin N → ℂ) ↦ t.2.1 (n, m)) :=
        (measurable_pi_apply (n, m)).comp (measurable_fst.comp measurable_snd)
      have h3 : Measurable (fun t : ℂ × (Fin N × Fin M → ℂ) × (Fin N → ℂ) ↦ conj (g1 t)) :=
        Complex.continuous_conj.measurable.comp hg1m
      exact ((h1.mul h2).mul h3).mul hg2m
    have h := hW_indep.comp hfWm hfRm
    have hR : (fun t : ℂ × (Fin N × Fin M → ℂ) × (Fin N → ℂ) ↦
          t.1 * t.2.1 (n, m) * conj (g1 t) * g2 t) ∘
        (fun ω ↦ (a ω, (fun p : Fin N × Fin M ↦ X p.1 p.2 ω), (fun k ↦ u k ω))) =
        (fun ω ↦ a ω * X n m ω * conj (S n m ω) * S n' m' ω) := by
      ext ω; simp [Function.comp_apply, hg1 ω, hg2 ω]
    rw [hR] at h
    exact h
  have hind_nn : ∀ m m' n n',
      IndepFun (fun ω ↦ W n m ω * conj (W n' m' ω))
        (fun ω ↦ conj (S n m ω) * S n' m' ω) μ := by
    intro m m' n n'
    obtain ⟨g1, hg1m, hg1⟩ := hS_from_tuple n m
    obtain ⟨g2, hg2m, hg2⟩ := hS_from_tuple n' m'
    have hfWm : Measurable (fun w : Fin N × Fin M → ℂ ↦ w (n, m) * conj (w (n', m'))) :=
      (measurable_pi_apply (n, m)).mul
        (Complex.continuous_conj.measurable.comp (measurable_pi_apply (n', m')))
    have hfSm : Measurable (fun t : ℂ × (Fin N × Fin M → ℂ) × (Fin N → ℂ) ↦
        conj (g1 t) * g2 t) :=
      (Complex.continuous_conj.measurable.comp hg1m).mul hg2m
    have h := hW_indep.comp hfWm hfSm
    have hR : (fun t : ℂ × (Fin N × Fin M → ℂ) × (Fin N → ℂ) ↦ conj (g1 t) * g2 t) ∘
        (fun ω ↦ (a ω, (fun p : Fin N × Fin M ↦ X p.1 p.2 ω), (fun k ↦ u k ω))) =
        (fun ω ↦ conj (S n m ω) * S n' m' ω) := by
      ext ω; simp [Function.comp_apply, hg1 ω, hg2 ω]
    rw [hR] at h
    exact h
  have hind_sc : ∀ (m : Fin M) (hne : m ≠ m_star) (n n' : Fin N),
      IndepFun (fun ω ↦ conj (X n' m_star ω))
        (fun ω ↦ ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * u n' ω) μ := by
    intro m hne n n'
    let idx : Fin N × {k : Fin M // k ≠ m_star} := (n, ⟨m, hne⟩)
    have hfXm : Measurable (fun x : Fin N → ℂ ↦ conj (x n')) :=
      Complex.continuous_conj.measurable.comp (measurable_pi_apply n')
    have hfRm : Measurable (fun t :
        ℂ × (Fin N × {k : Fin M // k ≠ m_star} → ℂ) × (Fin N → ℂ) ↦
        ((‖t.1‖ ^ 2 : ℝ) : ℂ) * ((‖t.2.1 idx‖ ^ 2 : ℝ) : ℂ) * t.2.2 n') := by
      have h1 : Measurable (fun t :
          ℂ × (Fin N × {k : Fin M // k ≠ m_star} → ℂ) × (Fin N → ℂ) ↦ ((‖t.1‖ ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_fst.norm.pow_const 2)
      have h2 : Measurable (fun t :
          ℂ × (Fin N × {k : Fin M // k ≠ m_star} → ℂ) × (Fin N → ℂ) ↦
          ((‖t.2.1 idx‖ ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (((measurable_pi_apply idx).comp (measurable_fst.comp measurable_snd)).norm.pow_const 2)
      have h3 : Measurable (fun t :
          ℂ × (Fin N × {k : Fin M // k ≠ m_star} → ℂ) × (Fin N → ℂ) ↦ t.2.2 n') :=
        (measurable_pi_apply n').comp (measurable_snd.comp measurable_snd)
      exact (h1.mul h2).mul h3
    exact hXm_indep.comp hfXm hfRm
  have hind_fail : ∀ n n' : Fin N,
      IndepFun (fun ω ↦ X n m_star ω * conj (X n' m_star ω))
        (fun ω ↦ ((‖a ω‖ ^ 2 : ℝ) : ℂ) * (conj (u n ω) * u n' ω)) μ := by
    intro n n'
    have hfXm : Measurable (fun x : Fin N → ℂ ↦ x n * conj (x n')) :=
      (measurable_pi_apply n).mul (Complex.continuous_conj.measurable.comp (measurable_pi_apply n'))
    have hfAUm : Measurable (fun t :
        ℂ × (Fin N × {k : Fin M // k ≠ m_star} → ℂ) × (Fin N → ℂ) ↦
        ((‖t.1‖ ^ 2 : ℝ) : ℂ) * (conj (t.2.2 n) * t.2.2 n')) := by
      have h1 : Measurable (fun t :
          ℂ × (Fin N × {k : Fin M // k ≠ m_star} → ℂ) × (Fin N → ℂ) ↦ ((‖t.1‖ ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_fst.norm.pow_const 2)
      have h2 : Measurable (fun t :
          ℂ × (Fin N × {k : Fin M // k ≠ m_star} → ℂ) × (Fin N → ℂ) ↦ conj (t.2.2 n)) :=
        Complex.continuous_conj.measurable.comp
          ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))
      have h3 : Measurable (fun t :
          ℂ × (Fin N × {k : Fin M // k ≠ m_star} → ℂ) × (Fin N → ℂ) ↦ t.2.2 n') :=
        (measurable_pi_apply n').comp (measurable_snd.comp measurable_snd)
      exact h1.mul (h2.mul h3)
    exact hXm_indep.comp hfXm hfAUm
  -- 1. Signal-noise cross terms integrate to 0.
  have hsn_term_int : ∀ m m' n n',
      Integrable (fun ω ↦
        a ω * X n m ω * conj (S n m ω) * conj (W n' m' ω) * S n' m' ω *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m') μ := by
    intro m m' n n'
    have hprod := (hind_sn m m' n n').integrable_mul
      (integrable_conj (hW_int n' m')) (hax_int n m n' m')
    exact (hprod.mul_const (delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m')).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
  have hsn_zero : ∀ m m' n n',
      ∫ ω, (a ω * X n m ω * conj (S n m ω) * conj (W n' m' ω) * S n' m' ω *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m').re ∂μ = 0 := by
    intro m m' n n'
    rw [integral_re_eq (hsn_term_int m m' n n')]
    have hrew : ∫ ω, a ω * X n m ω * conj (S n m ω) * conj (W n' m' ω) * S n' m' ω *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m' ∂μ =
        (∫ ω, conj (W n' m' ω) * (a ω * X n m ω * conj (S n m ω) * S n' m' ω) ∂μ) *
          (delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m') := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    rw [hrew]
    have hm1 : AEStronglyMeasurable (fun ω ↦ conj (W n' m' ω)) μ :=
      (Complex.continuous_conj.measurable.comp (hW_meas n' m')).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun ω ↦ a ω * X n m ω * conj (S n m ω) * S n' m' ω) μ :=
      (((ha_meas.mul (hX_meas n m)).mul
        (Complex.continuous_conj.measurable.comp (hS_meas n m))).mul (hS_meas n' m'))
        |>.aestronglyMeasurable
    rw [(hind_sn m m' n n').integral_fun_mul_eq_mul_integral hm1 hm2]
    have hconj_zero : ∫ ω, conj (W n' m' ω) ∂μ = 0 := by
      rw [integral_conj_eq (hW_int n' m'), hW_mean n' m', map_zero]
    rw [hconj_zero, zero_mul, zero_mul]; simp
  -- 2. Noise squared terms integrate to σ^2 (M - 1) N + σ^2 ∑_n E|u_n|^2.
  have hnn_term_int : ∀ m m' n n',
      Integrable (fun ω ↦
        W n m ω * conj (S n m ω) * conj (W n' m' ω) * S n' m' ω *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m') μ := by
    intro m m' n n'
    have hprod := (hind_nn m m' n n').integrable_mul
      (hW_prod_int n n' m m') (hS_prod_int n n' m m')
    exact (hprod.mul_const (delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m')).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
  have hnn_eval : ∀ m m' n n',
      ∫ ω, (W n m ω * conj (S n m ω) * conj (W n' m' ω) * S n' m' ω *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m').re ∂μ =
      if n = n' ∧ m = m' then σ ^ 2 * ∫ ω, ‖S n m ω‖ ^ 2 ∂μ else 0 := by
    intro m m' n n'
    rw [integral_re_eq (hnn_term_int m m' n n')]
    have hrew : ∫ ω, W n m ω * conj (S n m ω) * conj (W n' m' ω) * S n' m' ω *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m' ∂μ =
        (∫ ω, (W n m ω * conj (W n' m' ω)) * (conj (S n m ω) * S n' m' ω) ∂μ) *
          (delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m') := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    rw [hrew]
    have hm1 : AEStronglyMeasurable (fun ω ↦ W n m ω * conj (W n' m' ω)) μ :=
      ((hW_meas n m).mul (Complex.continuous_conj.measurable.comp (hW_meas n' m')))
        |>.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun ω ↦ conj (S n m ω) * S n' m' ω) μ :=
      ((Complex.continuous_conj.measurable.comp (hS_meas n m)).mul (hS_meas n' m'))
        |>.aestronglyMeasurable
    rw [(hind_nn m m' n n').integral_fun_mul_eq_mul_integral hm1 hm2, hW_cov n n' m m']
    split_ifs with hdiag
    · rcases hdiag with ⟨rfl, rfl⟩
      rw [delayDiffPhase_self, dopplerDiffPhase_self, mul_one, mul_one]
      have hSsq : ∀ ω, conj (S n m ω) * S n m ω = ((‖S n m ω‖ ^ 2 : ℝ) : ℂ) := fun ω ↦ by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hSsq]
      have hS_sq_int : Integrable (fun ω ↦ ‖S n m ω‖ ^ 2) μ := by
        by_cases hm : m = m_star
        · subst hm; simpa [S] using hu_sq_int n
        · simpa [S, substitutedRef_ne _ _ hm] using hX_sq_int n m
      rw [integral_ofReal_eq hS_sq_int, ← Complex.ofReal_mul, Complex.ofReal_re]
    · simp
  have hnoise_total :
      ∫ ω, (∑ m : Fin M, ∑ m' : Fin M, ∑ n : Fin N, ∑ n' : Fin N,
        W n m ω * conj (S n m ω) * conj (W n' m' ω) * S n' m' ω *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m').re ∂μ =
      σ ^ 2 * ((M - 1 : ℕ) : ℝ) * (N : ℝ) + σ ^ 2 * ∑ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ := by
    simp_rw [Complex.re_sum]
    rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦
      integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun n' _ ↦
        integrable_re (hnn_term_int m m' n n')]
    have hm_eval : ∀ m : Fin M,
        ∫ ω, (∑ m' : Fin M, ∑ n : Fin N, ∑ n' : Fin N,
          (W n m ω * conj (S n m ω) * conj (W n' m' ω) * S n' m' ω *
            delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m').re) ∂μ =
        ∑ n : Fin N, σ ^ 2 * ∫ ω, ‖S n m ω‖ ^ 2 ∂μ := by
      intro m
      rw [integral_finsetSum _ fun m' _ ↦ integrable_finsetSum _ fun n _ ↦
        integrable_finsetSum _ fun n' _ ↦ integrable_re (hnn_term_int m m' n n')]
      rw [Finset.sum_eq_single m]
      · rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun n' _ ↦
          integrable_re (hnn_term_int m m n n')]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_finsetSum _ fun n' _ ↦
          integrable_re (hnn_term_int m m n n')]
        rw [Finset.sum_eq_single n]
        · rw [hnn_eval m m n n]; simp
        · intro n' _ hne; rw [hnn_eval m m n n']; simp [hne.symm]
        · intro hn; exact absurd (Finset.mem_univ n) hn
      · intro m' _ hne
        rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun n' _ ↦
          integrable_re (hnn_term_int m m' n n')]
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        rw [integral_finsetSum _ fun n' _ ↦
          integrable_re (hnn_term_int m m' n n')]
        refine Finset.sum_eq_zero fun n' _ ↦ ?_
        rw [hnn_eval m m' n n']; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    simp_rw [hm_eval]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m_star), add_comm]
    have hknown : ∑ m ∈ Finset.univ.erase m_star, ∑ n : Fin N, σ ^ 2 * ∫ ω, ‖S n m ω‖ ^ 2 ∂μ =
        σ ^ 2 * ((M - 1 : ℕ) : ℝ) * (N : ℝ) := by
      have hterm : ∀ m ∈ Finset.univ.erase m_star,
          ∑ n : Fin N, σ ^ 2 * ∫ ω, ‖S n m ω‖ ^ 2 ∂μ = σ ^ 2 * (N : ℝ) := by
        intro m hm
        have hne : m ≠ m_star := (Finset.mem_erase.mp hm).1
        have h1 : ∀ n : Fin N, ∫ ω, ‖S n m ω‖ ^ 2 ∂μ = 1 := fun n ↦ by
          simpa [S, substitutedRef_ne _ _ hne] using hX_power n m hne
        simp [h1]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hfail : ∑ n : Fin N, σ ^ 2 * ∫ ω, ‖S n m_star ω‖ ^ 2 ∂μ =
        σ ^ 2 * ∑ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ by simp [S]
    rw [hknown, hfail]
  -- 3. Signal cross term (between known packets and m_star) integrates to 0.
  have hsc_term_int : ∀ m ∈ Finset.univ.erase m_star, ∀ n n' : Fin N,
      Integrable (fun ω ↦
        ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * conj (X n' m_star ω) * u n' ω *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m_star) μ := by
    intro m hm n n'
    have hne : m ≠ m_star := (Finset.mem_erase.mp hm).1
    have hprod := (hind_sc m hne n n').integrable_mul
      (integrable_conj (hXm_int n')) (haxu_int n m n' hne)
    exact (hprod.mul_const (delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m_star)).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
  have hsc_zero : ∀ m ∈ Finset.univ.erase m_star, ∀ n n' : Fin N,
      ∫ ω, (((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * conj (X n' m_star ω) * u n' ω *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m_star).re ∂μ = 0 := by
    intro m hm n n'
    have hne : m ≠ m_star := (Finset.mem_erase.mp hm).1
    rw [integral_re_eq (hsc_term_int m hm n n')]
    have hrew : ∫ ω, ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) *
          conj (X n' m_star ω) * u n' ω *
          delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m_star ∂μ =
        (∫ ω, conj (X n' m_star ω) *
          (((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * u n' ω) ∂μ) *
          (delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m_star) := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    rw [hrew]
    have hm1 : AEStronglyMeasurable (fun ω ↦ conj (X n' m_star ω)) μ :=
      (Complex.continuous_conj.measurable.comp (hX_meas n' m_star)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable
        (fun ω ↦ ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * u n' ω) μ :=
      (((Complex.continuous_ofReal.measurable.comp (ha_meas.norm.pow_const 2)).mul
        (Complex.continuous_ofReal.measurable.comp ((hX_meas n m).norm.pow_const 2))).mul
        (hu_meas n')).aestronglyMeasurable
    rw [(hind_sc m hne n n').integral_fun_mul_eq_mul_integral hm1 hm2]
    have hconj_zero : ∫ ω, conj (X n' m_star ω) ∂μ = 0 := by
      rw [integral_conj_eq (hXm_int n'), hXm_mean n', map_zero]
    rw [hconj_zero, zero_mul, zero_mul]; simp
  -- 4. Failed-packet signal term integrates to E[|a|^2] * ∑_n E[|u_n|^2].
  have hfail_pt : ∀ ω,
      ‖a ω‖ ^ 2 * ‖∑ n : Fin N, X n m_star ω * conj (u n ω) * delayGridPhase N n_g n‖ ^ 2 =
      ∑ n : Fin N, ∑ n' : Fin N,
        (((‖a ω‖ ^ 2 : ℝ) : ℂ) * (X n m_star ω * conj (X n' m_star ω)) *
          (conj (u n ω) * u n' ω) * delayDiffPhase N n_g n n').re := by
    intro ω
    rw [complex_norm_sq_eq_re (∑ n : Fin N, X n m_star ω * conj (u n ω) * delayGridPhase N n_g n),
      map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [← Complex.re_ofReal_mul]
    congr 1
    simp only [delayDiffPhase_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hfail_term_int : ∀ n n' : Fin N,
      Integrable (fun ω ↦
        ((‖a ω‖ ^ 2 : ℝ) : ℂ) * (X n m_star ω * conj (X n' m_star ω)) *
          (conj (u n ω) * u n' ω) * delayDiffPhase N n_g n n') μ := by
    intro n n'
    have hfm1 : Measurable (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_id.norm.pow_const 2)
    have hfm2 : Measurable (fun v : Fin N → ℂ ↦ conj (v n) * v n') :=
      (Complex.continuous_conj.measurable.comp (measurable_pi_apply n)).mul (measurable_pi_apply n')
    have hind_au : IndepFun (fun ω ↦ ((‖a ω‖ ^ 2 : ℝ) : ℂ))
        (fun ω ↦ conj (u n ω) * u n' ω) μ :=
      ha_indep_u.comp hfm1 hfm2
    have hau_int : Integrable (fun ω ↦ ((‖a ω‖ ^ 2 : ℝ) : ℂ) * (conj (u n ω) * u n' ω)) μ :=
      hind_au.integrable_mul ha_sq_int.ofReal (hu_prod_int n n')
    have hprod := (hind_fail n n').integrable_mul (hXm_prod_int n n') hau_int
    exact (hprod.mul_const (delayDiffPhase N n_g n n')).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
  have hfail_total :
      ∫ ω, ‖a ω‖ ^ 2 *
          ‖∑ n : Fin N, X n m_star ω * conj (u n ω) * delayGridPhase N n_g n‖ ^ 2 ∂μ =
      (∫ ω, ‖a ω‖ ^ 2 ∂μ) * ∑ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ := by
    simp_rw [hfail_pt]
    rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun n' _ ↦
      integrable_re (hfail_term_int n n')]
    have hdiag : ∀ n : Fin N,
        ∫ ω, (∑ n' : Fin N,
          (((‖a ω‖ ^ 2 : ℝ) : ℂ) * (X n m_star ω * conj (X n' m_star ω)) *
            (conj (u n ω) * u n' ω) * delayDiffPhase N n_g n n').re) ∂μ =
        (∫ ω, ‖a ω‖ ^ 2 ∂μ) * ∫ ω, ‖u n ω‖ ^ 2 ∂μ := by
      intro n
      rw [integral_finsetSum _ fun n' _ ↦ integrable_re (hfail_term_int n n')]
      have heach : ∀ n' : Fin N,
          ∫ ω, (((‖a ω‖ ^ 2 : ℝ) : ℂ) * (X n m_star ω * conj (X n' m_star ω)) *
            (conj (u n ω) * u n' ω) * delayDiffPhase N n_g n n').re ∂μ =
          if n = n' then (∫ ω, ‖a ω‖ ^ 2 ∂μ) * ∫ ω, ‖u n ω‖ ^ 2 ∂μ else 0 := by
        intro n'
        rw [integral_re_eq (hfail_term_int n n')]
        have hrew : ∫ ω, ((‖a ω‖ ^ 2 : ℝ) : ℂ) * (X n m_star ω * conj (X n' m_star ω)) *
              (conj (u n ω) * u n' ω) * delayDiffPhase N n_g n n' ∂μ =
            (∫ ω, (X n m_star ω * conj (X n' m_star ω)) *
              (((‖a ω‖ ^ 2 : ℝ) : ℂ) * (conj (u n ω) * u n' ω)) ∂μ) *
              delayDiffPhase N n_g n n' := by
          rw [← integral_mul_const]
          exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
        rw [hrew]
        have hm1 : AEStronglyMeasurable (fun ω ↦ X n m_star ω * conj (X n' m_star ω)) μ :=
          ((hX_meas n m_star).mul (Complex.continuous_conj.measurable.comp (hX_meas n' m_star)))
            |>.aestronglyMeasurable
        have hm2 : AEStronglyMeasurable
            (fun ω ↦ ((‖a ω‖ ^ 2 : ℝ) : ℂ) * (conj (u n ω) * u n' ω)) μ :=
          ((Complex.continuous_ofReal.measurable.comp (ha_meas.norm.pow_const 2)).mul
            ((Complex.continuous_conj.measurable.comp (hu_meas n)).mul (hu_meas n')))
            |>.aestronglyMeasurable
        rw [(hind_fail n n').integral_fun_mul_eq_mul_integral hm1 hm2, hXm_cov n n']
        split_ifs with hnn
        · subst hnn
          rw [one_mul, delayDiffPhase_self, mul_one]
          have hind_au : IndepFun (fun ω ↦ ((‖a ω‖ ^ 2 : ℝ) : ℂ))
              (fun ω ↦ ((‖u n ω‖ ^ 2 : ℝ) : ℂ)) μ :=
            ha_indep_u.comp
              (Complex.continuous_ofReal.measurable.comp (measurable_id.norm.pow_const 2))
              (Complex.continuous_ofReal.measurable.comp
                ((measurable_pi_apply n).norm.pow_const 2))
          have hu_sq : ∀ ω, conj (u n ω) * u n ω = ((‖u n ω‖ ^ 2 : ℝ) : ℂ) := fun ω ↦ by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp_rw [hu_sq]
          have hmA : AEStronglyMeasurable (fun ω ↦ ((‖a ω‖ ^ 2 : ℝ) : ℂ)) μ :=
            (Complex.continuous_ofReal.measurable.comp (ha_meas.norm.pow_const 2))
              |>.aestronglyMeasurable
          have hmU : AEStronglyMeasurable (fun ω ↦ ((‖u n ω‖ ^ 2 : ℝ) : ℂ)) μ :=
            (Complex.continuous_ofReal.measurable.comp ((hu_meas n).norm.pow_const 2))
              |>.aestronglyMeasurable
          rw [hind_au.integral_fun_mul_eq_mul_integral hmA hmU,
            integral_ofReal_eq ha_sq_int,
            integral_ofReal_eq (hu_sq_int n)]
          simp
        · simp
      simp_rw [heach]
      simp
    simp_rw [hdiag, ← Finset.mul_sum]
  -- 5. Combine all five terms via matchedFilter_norm_sq_decomp and signal_norm_sq_decomp.
  let fO : Ω → ℝ := fun ω ↦ knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star n_g v
  let fSC : Ω → ℝ := fun ω ↦
    2 * (∑ m ∈ Finset.univ.erase m_star, ∑ n : Fin N, ∑ n' : Fin N,
      ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * conj (X n' m_star ω) * u n' ω *
        delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m_star).re
  let fFail : Ω → ℝ := fun ω ↦
    ‖a ω‖ ^ 2 * ‖∑ n : Fin N, X n m_star ω * conj (u n ω) * delayGridPhase N n_g n‖ ^ 2
  let fSN : Ω → ℝ := fun ω ↦
    2 * (∑ m : Fin M, ∑ m' : Fin M, ∑ n : Fin N, ∑ n' : Fin N,
      a ω * X n m ω * conj (S n m ω) * conj (W n' m' ω) * S n' m' ω *
        delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m').re
  let fNN : Ω → ℝ := fun ω ↦
    (∑ m : Fin M, ∑ m' : Fin M, ∑ n : Fin N, ∑ n' : Fin N,
      W n m ω * conj (S n m ω) * conj (W n' m' ω) * S n' m' ω *
        delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m').re
  have hpoint : ∀ ω,
      ‖matchedFilterOutput
        (singleTargetReceived 0 0 (a ω) (fun n m ↦ X n m ω) (fun n m ↦ W n m ω))
        (substitutedRef (fun n m ↦ X n m ω) (fun n ↦ u n ω) m_star) n_g v‖ ^ 2 =
      (((fO ω + fSC ω) + fFail ω) + fSN ω) + fNN ω := by
    intro ω
    rw [matchedFilter_norm_sq_decomp (a ω) (fun n m ↦ X n m ω) (fun n m ↦ W n m ω)
      (fun n m ↦ S n m ω) n_g v]
    rw [signal_norm_sq_decomp (a ω) (fun n m ↦ X n m ω) (fun n ↦ u n ω) m_star n_g v]
  have hfO_int : Integrable fO μ := hO_int n_g v
  have hfSC_int : Integrable fSC μ := by
    simp only [fSC, Complex.re_sum]
    exact (integrable_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun n _ ↦
      integrable_finsetSum _ fun n' _ ↦
        integrable_re (hsc_term_int m hm n n')).const_mul 2
  have hfFail_int : Integrable fFail μ := by
    simp only [fFail, hfail_pt]
    exact integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun n' _ ↦
      integrable_re (hfail_term_int n n')
  have hfSN_int : Integrable fSN μ := by
    simp only [fSN, Complex.re_sum]
    exact (integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦
      integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun n' _ ↦
        integrable_re (hsn_term_int m m' n n')).const_mul 2
  have hfNN_int : Integrable fNN μ := by
    simp only [fNN, Complex.re_sum]
    exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦
      integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun n' _ ↦
        integrable_re (hnn_term_int m m' n n')
  have h12 : Integrable (fun ω ↦ fO ω + fSC ω) μ := hfO_int.add hfSC_int
  have h123 : Integrable (fun ω ↦ (fO ω + fSC ω) + fFail ω) μ := h12.add hfFail_int
  have h1234 : Integrable (fun ω ↦ ((fO ω + fSC ω) + fFail ω) + fSN ω) μ := h123.add hfSN_int
  have htot_int : Integrable (fun ω ↦ (((fO ω + fSC ω) + fFail ω) + fSN ω) + fNN ω) μ :=
    h1234.add hfNN_int
  refine ⟨htot_int.congr (Filter.Eventually.of_forall fun ω ↦ (hpoint ω).symm), ?_⟩
  simp_rw [hpoint]
  rw [integral_add h1234 hfNN_int, integral_add h123 hfSN_int,
    integral_add h12 hfFail_int, integral_add hfO_int hfSC_int]
  have hsc_tot : ∫ ω, fSC ω ∂μ = 0 := by
    simp only [fSC]
    rw [integral_const_mul]
    simp_rw [Complex.re_sum]
    rw [integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun n _ ↦
      integrable_finsetSum _ fun n' _ ↦ integrable_re (hsc_term_int m hm n n')]
    have h0 : ∑ m ∈ Finset.univ.erase m_star,
        ∫ ω, (∑ n : Fin N, ∑ n' : Fin N,
          (((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * conj (X n' m_star ω) * u n' ω *
            delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m_star).re) ∂μ = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun n' _ ↦
        integrable_re (hsc_term_int m hm n n')]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [integral_finsetSum _ fun n' _ ↦ integrable_re (hsc_term_int m hm n n')]
      exact Finset.sum_eq_zero fun n' _ ↦ hsc_zero m hm n n'
    rw [h0, mul_zero]
  have hsn_tot : ∫ ω, fSN ω ∂μ = 0 := by
    simp only [fSN]
    rw [integral_const_mul]
    simp_rw [Complex.re_sum]
    rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦
      integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun n' _ ↦
        integrable_re (hsn_term_int m m' n n')]
    have h0 : ∑ m : Fin M,
        ∫ ω, (∑ m' : Fin M, ∑ n : Fin N, ∑ n' : Fin N,
          (a ω * X n m ω * conj (S n m ω) * conj (W n' m' ω) * S n' m' ω *
            delayDiffPhase N n_g n n' * dopplerDiffPhase M v m m').re) ∂μ = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [integral_finsetSum _ fun m' _ ↦ integrable_finsetSum _ fun n _ ↦
        integrable_finsetSum _ fun n' _ ↦ integrable_re (hsn_term_int m m' n n')]
      refine Finset.sum_eq_zero fun m' _ ↦ ?_
      rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun n' _ ↦
        integrable_re (hsn_term_int m m' n n')]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [integral_finsetSum _ fun n' _ ↦ integrable_re (hsn_term_int m m' n n')]
      exact Finset.sum_eq_zero fun n' _ ↦ hsn_zero m m' n n'
    rw [h0, mul_zero]
  rw [hsc_tot, hsn_tot, show ∫ ω, fFail ω ∂μ = _ from hfail_total,
    show ∫ ω, fNN ω ∂μ = _ from hnoise_total]
  ring

/-- Closed-form expectation of $|r_{n_g, v}|^2$ (Appendix A Eqs. `equ:E_r_nv` and `equ:term1`):
for every grid point $(n_g, v)$,
$\mathbb{E}[|r_{n_g, v}|^2] = \mathbb{E}[O_{n_g, v}] + \sigma^2 (M - 1) N +
(\sigma^2 + \mathbb{E}[|a|^2]) \sum_n \mathbb{E}[|u_n|^2]$. -/
theorem expected_matchedFilter_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N M : ℕ}
    (m_star : Fin M) (σ : ℝ)
    (a : Ω → ℂ) (X W : Fin N → Fin M → Ω → ℂ) (u : Fin N → Ω → ℂ)
    (ha_meas : Measurable a)
    (hX_meas : ∀ n m, Measurable (X n m))
    (hW_meas : ∀ n m, Measurable (W n m))
    (hu_meas : ∀ n, Measurable (u n))
    (ha_sq_int : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ)
    (hX_sq_int : ∀ n m, Integrable (fun ω ↦ ‖X n m ω‖ ^ 2) μ)
    (hW_int : ∀ n m, Integrable (W n m) μ)
    (hW_prod_int : ∀ n n' m m', Integrable (fun ω ↦ W n m ω * conj (W n' m' ω)) μ)
    (hu_sq_int : ∀ n, Integrable (fun ω ↦ ‖u n ω‖ ^ 2) μ)
    (hu_prod_int : ∀ n n', Integrable (fun ω ↦ conj (u n ω) * u n' ω) μ)
    (hXm_int : ∀ n, Integrable (X n m_star) μ)
    (hXm_prod_int : ∀ n n', Integrable (fun ω ↦ X n m_star ω * conj (X n' m_star ω)) μ)
    (hO_int : ∀ n_g v, Integrable (fun ω ↦
      knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star n_g v) μ)
    (hax_int : ∀ n m n' m', Integrable (fun ω ↦
      a ω * X n m ω * conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (hS_prod_int : ∀ n n' m m', Integrable (fun ω ↦
      conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (haxu_int : ∀ n m n', m ≠ m_star → Integrable (fun ω ↦
      ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * u n' ω) μ)
    (hW_indep : IndepFun (fun ω (p : Fin N × Fin M) ↦ W p.1 p.2 ω)
      (fun ω ↦ (a ω, (fun (p : Fin N × Fin M) ↦ X p.1 p.2 ω), (fun n ↦ u n ω))) μ)
    (hXm_indep : IndepFun (fun ω (n : Fin N) ↦ X n m_star ω)
      (fun ω ↦ (a ω,
        (fun (p : Fin N × {m : Fin M // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
        (fun n ↦ u n ω))) μ)
    (ha_indep_u : IndepFun a (fun ω (n : Fin N) ↦ u n ω) μ)
    (hW_mean : ∀ n m, ∫ ω, W n m ω ∂μ = 0)
    (hW_cov : ∀ n n' m m',
      ∫ ω, W n m ω * conj (W n' m' ω) ∂μ =
        if n = n' ∧ m = m' then ((σ ^ 2 : ℝ) : ℂ) else 0)
    (hX_power : ∀ n m, m ≠ m_star → ∫ ω, ‖X n m ω‖ ^ 2 ∂μ = 1)
    (hXm_mean : ∀ n, ∫ ω, X n m_star ω ∂μ = 0)
    (hXm_cov : ∀ n n',
      ∫ ω, X n m_star ω * conj (X n' m_star ω) ∂μ = if n = n' then 1 else 0)
    (n_g v : ℤ) :
    ∫ ω, ‖matchedFilterOutput
      (singleTargetReceived 0 0 (a ω) (fun n m ↦ X n m ω) (fun n m ↦ W n m ω))
      (substitutedRef (fun n m ↦ X n m ω) (fun n ↦ u n ω) m_star) n_g v‖ ^ 2 ∂μ =
    (∫ ω, knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star n_g v ∂μ) +
      σ ^ 2 * ((M - 1 : ℕ) : ℝ) * (N : ℝ) +
      (σ ^ 2 + ∫ ω, ‖a ω‖ ^ 2 ∂μ) * ∑ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ :=
  (integrable_and_expected_matchedFilter_norm_sq m_star σ a X W u ha_meas hX_meas hW_meas
    hu_meas ha_sq_int hX_sq_int hW_int hW_prod_int hu_sq_int hu_prod_int hXm_int hXm_prod_int
    hO_int hax_int hS_prod_int haxu_int hW_indep hXm_indep ha_indep_u hW_mean hW_cov hX_power
    hXm_mean hXm_cov n_g v).2

/-- General single-target $(n_0, v_0)$ integrability and expectation identity via
`matchedFilterOutput_shift` (`main.tex:1049`). -/
private theorem integrable_and_expected_matchedFilter_norm_sq_at {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N M : ℕ}
    (n₀ v₀ : ℤ) (m_star : Fin M) (σ : ℝ)
    (a : Ω → ℂ) (X W : Fin N → Fin M → Ω → ℂ) (u : Fin N → Ω → ℂ)
    (ha_meas : Measurable a)
    (hX_meas : ∀ n m, Measurable (X n m))
    (hW_meas : ∀ n m, Measurable (W n m))
    (hu_meas : ∀ n, Measurable (u n))
    (ha_sq_int : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ)
    (hX_sq_int : ∀ n m, Integrable (fun ω ↦ ‖X n m ω‖ ^ 2) μ)
    (hW_int : ∀ n m, Integrable (W n m) μ)
    (hW_prod_int : ∀ n n' m m', Integrable (fun ω ↦ W n m ω * conj (W n' m' ω)) μ)
    (hu_sq_int : ∀ n, Integrable (fun ω ↦ ‖u n ω‖ ^ 2) μ)
    (hu_prod_int : ∀ n n', Integrable (fun ω ↦ conj (u n ω) * u n' ω) μ)
    (hXm_int : ∀ n, Integrable (X n m_star) μ)
    (hXm_prod_int : ∀ n n', Integrable (fun ω ↦ X n m_star ω * conj (X n' m_star ω)) μ)
    (hO_int : ∀ n_g v, Integrable (fun ω ↦
      knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star n_g v) μ)
    (hax_int : ∀ n m n' m', Integrable (fun ω ↦
      a ω * X n m ω * conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (hS_prod_int : ∀ n n' m m', Integrable (fun ω ↦
      conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (haxu_int : ∀ n m n', m ≠ m_star → Integrable (fun ω ↦
      ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * u n' ω) μ)
    (hW_indep : IndepFun (fun ω (p : Fin N × Fin M) ↦ W p.1 p.2 ω)
      (fun ω ↦ (a ω, (fun (p : Fin N × Fin M) ↦ X p.1 p.2 ω), (fun n ↦ u n ω))) μ)
    (hXm_indep : IndepFun (fun ω (n : Fin N) ↦ X n m_star ω)
      (fun ω ↦ (a ω,
        (fun (p : Fin N × {m : Fin M // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
        (fun n ↦ u n ω))) μ)
    (ha_indep_u : IndepFun a (fun ω (n : Fin N) ↦ u n ω) μ)
    (hW_mean : ∀ n m, ∫ ω, W n m ω ∂μ = 0)
    (hW_cov : ∀ n n' m m',
      ∫ ω, W n m ω * conj (W n' m' ω) ∂μ =
        if n = n' ∧ m = m' then ((σ ^ 2 : ℝ) : ℂ) else 0)
    (hX_power : ∀ n m, m ≠ m_star → ∫ ω, ‖X n m ω‖ ^ 2 ∂μ = 1)
    (hXm_mean : ∀ n, ∫ ω, X n m_star ω ∂μ = 0)
    (hXm_cov : ∀ n n',
      ∫ ω, X n m_star ω * conj (X n' m_star ω) ∂μ = if n = n' then 1 else 0)
    (n_g v : ℤ) :
    Integrable (fun ω ↦ ‖matchedFilterOutput
      (singleTargetReceived n₀ v₀ (a ω) (fun n m ↦ X n m ω) (fun n m ↦ W n m ω))
      (substitutedRef (fun n m ↦ X n m ω) (fun n ↦ u n ω) m_star) n_g v‖ ^ 2) μ ∧
    ∫ ω, ‖matchedFilterOutput
      (singleTargetReceived n₀ v₀ (a ω) (fun n m ↦ X n m ω) (fun n m ↦ W n m ω))
      (substitutedRef (fun n m ↦ X n m ω) (fun n ↦ u n ω) m_star) n_g v‖ ^ 2 ∂μ =
    (∫ ω, knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star (n_g + n₀) (v + v₀) ∂μ) +
      σ ^ 2 * ((M - 1 : ℕ) : ℝ) * (N : ℝ) +
      (σ ^ 2 + ∫ ω, ‖a ω‖ ^ 2 ∂μ) * ∑ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ := by
  let φ : Fin N → Fin M → ℂ := fun n m ↦ delayGridPhase N n₀ n * dopplerGridPhase M v₀ m
  let W' : Fin N → Fin M → Ω → ℂ := fun n m ω ↦ W n m ω * conj (φ n m)
  have hshift : ∀ ω,
      matchedFilterOutput
        (singleTargetReceived n₀ v₀ (a ω) (fun n m ↦ X n m ω) (fun n m ↦ W n m ω))
        (substitutedRef (fun n m ↦ X n m ω) (fun n ↦ u n ω) m_star) n_g v =
      matchedFilterOutput
        (singleTargetReceived 0 0 (a ω) (fun n m ↦ X n m ω) (fun n m ↦ W' n m ω))
        (substitutedRef (fun n m ↦ X n m ω) (fun n ↦ u n ω) m_star) (n_g + n₀) (v + v₀) :=
    fun ω ↦ matchedFilterOutput_shift n₀ v₀ (a ω) (fun n m ↦ X n m ω) (fun n m ↦ W n m ω)
      (substitutedRef (fun n m ↦ X n m ω) (fun n ↦ u n ω) m_star) n_g v
  have hW'_meas : ∀ n m, Measurable (W' n m) := fun n m ↦ (hW_meas n m).mul measurable_const
  have hW'_int : ∀ n m, Integrable (W' n m) μ := fun n m ↦ (hW_int n m).mul_const _
  have hW'_prod_int : ∀ n n' m m', Integrable (fun ω ↦ W' n m ω * conj (W' n' m' ω)) μ := by
    intro n n' m m'
    refine ((hW_prod_int n n' m m').mul_const (conj (φ n m) * φ n' m')).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [W', map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hW'_indep : IndepFun (fun ω (p : Fin N × Fin M) ↦ W' p.1 p.2 ω)
      (fun ω ↦ (a ω, (fun (p : Fin N × Fin M) ↦ X p.1 p.2 ω), (fun n ↦ u n ω))) μ := by
    have hrot : Measurable (fun (w : Fin N × Fin M → ℂ) (p : Fin N × Fin M) ↦
        w p * conj (φ p.1 p.2)) :=
      measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p).mul measurable_const
    exact hW_indep.comp hrot measurable_id
  have hW'_mean : ∀ n m, ∫ ω, W' n m ω ∂μ = 0 := by
    intro n m
    simp only [W']
    rw [integral_mul_const, hW_mean n m, zero_mul]
  have hW'_cov : ∀ n n' m m',
      ∫ ω, W' n m ω * conj (W' n' m' ω) ∂μ =
        if n = n' ∧ m = m' then ((σ ^ 2 : ℝ) : ℂ) else 0 := by
    intro n n' m m'
    have hrew : (fun ω ↦ W' n m ω * conj (W' n' m' ω)) =
        fun ω ↦ (W n m ω * conj (W n' m' ω)) * (conj (φ n m) * φ n' m') := by
      ext ω
      simp only [W', map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    rw [hrew, integral_mul_const, hW_cov n n' m m']
    split_ifs with hdiag
    · rcases hdiag with ⟨rfl, rfl⟩
      have hφ1 : conj (φ n m) * φ n m = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp [φ]
      rw [hφ1, mul_one]
    · simp
  simp_rw [hshift]
  exact integrable_and_expected_matchedFilter_norm_sq m_star σ a X W' u ha_meas hX_meas hW'_meas
    hu_meas ha_sq_int hX_sq_int hW'_int hW'_prod_int hu_sq_int hu_prod_int hXm_int hXm_prod_int
    hO_int hax_int hS_prod_int haxu_int hW'_indep hXm_indep ha_indep_u hW'_mean hW'_cov hX_power
    hXm_mean hXm_cov (n_g + n₀) (v + v₀)

/-- General single-target $(n_0, v_0)$ exact PSR formula (`main.tex:1049`, `main.tex:1146-1147`):
for any target delay-Doppler pair $(n_0, v_0)$ with matched-filter peak
`peak ∈ delayDopplerGrid N_G M` and even $M$, the exact PSR equals the known-signal difference
minus $(N_G M - 2) \sigma^2 (M - 1) N$ minus
$(N_G M - 2)(\sigma^2 + \mathbb{E}[|a|^2]) \sum_n \mathbb{E}[|u_n|^2]$. -/
theorem psr_exact_formula_at {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N M N_G : ℕ}
    (hM_even : Even M) {peak : ℤ × ℤ} (hpeak : peak ∈ delayDopplerGrid N_G M)
    (n₀ v₀ : ℤ) (m_star : Fin M) (σ : ℝ)
    (a : Ω → ℂ) (X W : Fin N → Fin M → Ω → ℂ) (u : Fin N → Ω → ℂ)
    (ha_meas : Measurable a)
    (hX_meas : ∀ n m, Measurable (X n m))
    (hW_meas : ∀ n m, Measurable (W n m))
    (hu_meas : ∀ n, Measurable (u n))
    (ha_sq_int : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ)
    (hX_sq_int : ∀ n m, Integrable (fun ω ↦ ‖X n m ω‖ ^ 2) μ)
    (hW_int : ∀ n m, Integrable (W n m) μ)
    (hW_prod_int : ∀ n n' m m', Integrable (fun ω ↦ W n m ω * conj (W n' m' ω)) μ)
    (hu_sq_int : ∀ n, Integrable (fun ω ↦ ‖u n ω‖ ^ 2) μ)
    (hu_prod_int : ∀ n n', Integrable (fun ω ↦ conj (u n ω) * u n' ω) μ)
    (hXm_int : ∀ n, Integrable (X n m_star) μ)
    (hXm_prod_int : ∀ n n', Integrable (fun ω ↦ X n m_star ω * conj (X n' m_star ω)) μ)
    (hO_int : ∀ n_g v, Integrable (fun ω ↦
      knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star n_g v) μ)
    (hax_int : ∀ n m n' m', Integrable (fun ω ↦
      a ω * X n m ω * conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (hS_prod_int : ∀ n n' m m', Integrable (fun ω ↦
      conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (haxu_int : ∀ n m n', m ≠ m_star → Integrable (fun ω ↦
      ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * u n' ω) μ)
    (hW_indep : IndepFun (fun ω (p : Fin N × Fin M) ↦ W p.1 p.2 ω)
      (fun ω ↦ (a ω, (fun (p : Fin N × Fin M) ↦ X p.1 p.2 ω), (fun n ↦ u n ω))) μ)
    (hXm_indep : IndepFun (fun ω (n : Fin N) ↦ X n m_star ω)
      (fun ω ↦ (a ω,
        (fun (p : Fin N × {m : Fin M // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
        (fun n ↦ u n ω))) μ)
    (ha_indep_u : IndepFun a (fun ω (n : Fin N) ↦ u n ω) μ)
    (hW_mean : ∀ n m, ∫ ω, W n m ω ∂μ = 0)
    (hW_cov : ∀ n n' m m',
      ∫ ω, W n m ω * conj (W n' m' ω) ∂μ =
        if n = n' ∧ m = m' then ((σ ^ 2 : ℝ) : ℂ) else 0)
    (hX_power : ∀ n m, m ≠ m_star → ∫ ω, ‖X n m ω‖ ^ 2 ∂μ = 1)
    (hXm_mean : ∀ n, ∫ ω, X n m_star ω ∂μ = 0)
    (hXm_cov : ∀ n n',
      ∫ ω, X n m_star ω * conj (X n' m_star ω) ∂μ = if n = n' then 1 else 0) :
    peakToSidelobeRatioAt N_G peak μ
      (fun n m ω ↦ singleTargetReceived n₀ v₀ (a ω) (fun i j ↦ X i j ω) (fun i j ↦ W i j ω) n m)
      (fun n m ω ↦ substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) =
    ((∫ ω, knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star (peak.1 + n₀) (peak.2 + v₀) ∂μ) -
      ∑ p ∈ (delayDopplerGrid N_G M).erase peak,
        ∫ ω, knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star (p.1 + n₀) (p.2 + v₀) ∂μ) -
      (((N_G * M : ℕ) : ℝ) - 2) * (σ ^ 2 * ((M - 1 : ℕ) : ℝ) * (N : ℝ)) -
      (((N_G * M : ℕ) : ℝ) - 2) *
        ((σ ^ 2 + ∫ ω, ‖a ω‖ ^ 2 ∂μ) * ∑ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ) := by
  have hall := fun n_g v ↦ integrable_and_expected_matchedFilter_norm_sq_at n₀ v₀ m_star σ a X W u
    ha_meas hX_meas hW_meas hu_meas ha_sq_int hX_sq_int hW_int hW_prod_int hu_sq_int hu_prod_int
    hXm_int hXm_prod_int hO_int hax_int hS_prod_int haxu_int hW_indep hXm_indep ha_indep_u hW_mean
    hW_cov hX_power hXm_mean hXm_cov n_g v
  rw [peakToSidelobeRatioAt_def]
  rw [integral_sub (hall peak.1 peak.2).1 (integrable_finsetSum _ fun p _ ↦ (hall p.1 p.2).1)]
  rw [integral_finsetSum _ fun p _ ↦ (hall p.1 p.2).1]
  simp_rw [fun n_g v ↦ (hall n_g v).2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const]
  have hcard : ((delayDopplerGrid N_G M).erase peak).card = N_G * M - 1 := by
    rw [Finset.card_erase_of_mem hpeak, card_delayDopplerGrid hM_even]
  have hpos : 1 ≤ N_G * M := by
    rw [← card_delayDopplerGrid hM_even]
    exact Finset.card_pos.mpr ⟨peak, hpeak⟩
  rw [hcard, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hpos, Nat.cast_one]
  ring

/-- Repaired exact PSR formula at target $(0, 0)$ (Appendix A, `main.tex:1146-1147`): when
$N_G \ge 1$ and $M \ge 2$ is even, the peak-to-sidelobe ratio equals
$\left(\mathbb{E}[O_{0,0}] - \sum_{(n_g, v) \neq (0, 0)} \mathbb{E}[O_{n_g, v}]\right)
 - (N_G M - 2) \sigma^2 (M - 1) N
 - (N_G M - 2)(\sigma^2 + \mathbb{E}[|a|^2]) \sum_n \mathbb{E}[|u_n|^2]$.
The factor $-(N_G M - 2)$ arises from combining $+1$ at the peak $(0, 0)$ with $-(N_G M - 1)$
across the sidelobes. -/
theorem psr_exact_formula {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N M N_G : ℕ}
    (hNG : 1 ≤ N_G) (hM_even : Even M) (hM_ge : 2 ≤ M)
    (m_star : Fin M) (σ : ℝ)
    (a : Ω → ℂ) (X W : Fin N → Fin M → Ω → ℂ) (u : Fin N → Ω → ℂ)
    (ha_meas : Measurable a)
    (hX_meas : ∀ n m, Measurable (X n m))
    (hW_meas : ∀ n m, Measurable (W n m))
    (hu_meas : ∀ n, Measurable (u n))
    (ha_sq_int : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ)
    (hX_sq_int : ∀ n m, Integrable (fun ω ↦ ‖X n m ω‖ ^ 2) μ)
    (hW_int : ∀ n m, Integrable (W n m) μ)
    (hW_prod_int : ∀ n n' m m', Integrable (fun ω ↦ W n m ω * conj (W n' m' ω)) μ)
    (hu_sq_int : ∀ n, Integrable (fun ω ↦ ‖u n ω‖ ^ 2) μ)
    (hu_prod_int : ∀ n n', Integrable (fun ω ↦ conj (u n ω) * u n' ω) μ)
    (hXm_int : ∀ n, Integrable (X n m_star) μ)
    (hXm_prod_int : ∀ n n', Integrable (fun ω ↦ X n m_star ω * conj (X n' m_star ω)) μ)
    (hO_int : ∀ n_g v, Integrable (fun ω ↦
      knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star n_g v) μ)
    (hax_int : ∀ n m n' m', Integrable (fun ω ↦
      a ω * X n m ω * conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (hS_prod_int : ∀ n n' m m', Integrable (fun ω ↦
      conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (haxu_int : ∀ n m n', m ≠ m_star → Integrable (fun ω ↦
      ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * u n' ω) μ)
    (hW_indep : IndepFun (fun ω (p : Fin N × Fin M) ↦ W p.1 p.2 ω)
      (fun ω ↦ (a ω, (fun (p : Fin N × Fin M) ↦ X p.1 p.2 ω), (fun n ↦ u n ω))) μ)
    (hXm_indep : IndepFun (fun ω (n : Fin N) ↦ X n m_star ω)
      (fun ω ↦ (a ω,
        (fun (p : Fin N × {m : Fin M // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
        (fun n ↦ u n ω))) μ)
    (ha_indep_u : IndepFun a (fun ω (n : Fin N) ↦ u n ω) μ)
    (hW_mean : ∀ n m, ∫ ω, W n m ω ∂μ = 0)
    (hW_cov : ∀ n n' m m',
      ∫ ω, W n m ω * conj (W n' m' ω) ∂μ =
        if n = n' ∧ m = m' then ((σ ^ 2 : ℝ) : ℂ) else 0)
    (hX_power : ∀ n m, m ≠ m_star → ∫ ω, ‖X n m ω‖ ^ 2 ∂μ = 1)
    (hXm_mean : ∀ n, ∫ ω, X n m_star ω ∂μ = 0)
    (hXm_cov : ∀ n n',
      ∫ ω, X n m_star ω * conj (X n' m_star ω) ∂μ = if n = n' then 1 else 0) :
    peakToSidelobeRatio N_G μ
      (fun n m ω ↦ singleTargetReceived 0 0 (a ω) (fun i j ↦ X i j ω) (fun i j ↦ W i j ω) n m)
      (fun n m ω ↦ substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) =
    ((∫ ω, knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star 0 0 ∂μ) -
      ∑ p ∈ (delayDopplerGrid N_G M).erase (0, 0),
        ∫ ω, knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star p.1 p.2 ∂μ) -
      (((N_G * M : ℕ) : ℝ) - 2) * (σ ^ 2 * ((M - 1 : ℕ) : ℝ) * (N : ℝ)) -
      (((N_G * M : ℕ) : ℝ) - 2) *
        ((σ ^ 2 + ∫ ω, ‖a ω‖ ^ 2 ∂μ) * ∑ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ) := by
  have h := psr_exact_formula_at hM_even (zero_mem_delayDopplerGrid hNG hM_ge) 0 0 m_star σ a X W u
    ha_meas hX_meas hW_meas hu_meas ha_sq_int hX_sq_int hW_int hW_prod_int hu_sq_int hu_prod_int
    hXm_int hXm_prod_int hO_int hax_int hS_prod_int haxu_int hW_indep hXm_indep ha_indep_u hW_mean
    hW_cov hX_power hXm_mean hXm_cov
  simpa [peakToSidelobeRatio_def] using h

/-- Transfer of the Appendix A integrability and independence hypotheses from any substitution `u`
to the zero substitution `0`. -/
private theorem psr_exact_formula_at_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N M N_G : ℕ}
    (hM_even : Even M) {peak : ℤ × ℤ} (hpeak : peak ∈ delayDopplerGrid N_G M)
    (n₀ v₀ : ℤ) (m_star : Fin M) (σ : ℝ)
    (a : Ω → ℂ) (X W : Fin N → Fin M → Ω → ℂ) (u : Fin N → Ω → ℂ)
    (ha_meas : Measurable a)
    (hX_meas : ∀ n m, Measurable (X n m))
    (hW_meas : ∀ n m, Measurable (W n m))
    (ha_sq_int : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ)
    (hX_sq_int : ∀ n m, Integrable (fun ω ↦ ‖X n m ω‖ ^ 2) μ)
    (hW_int : ∀ n m, Integrable (W n m) μ)
    (hW_prod_int : ∀ n n' m m', Integrable (fun ω ↦ W n m ω * conj (W n' m' ω)) μ)
    (hXm_int : ∀ n, Integrable (X n m_star) μ)
    (hXm_prod_int : ∀ n n', Integrable (fun ω ↦ X n m_star ω * conj (X n' m_star ω)) μ)
    (hO_int : ∀ n_g v, Integrable (fun ω ↦
      knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star n_g v) μ)
    (hax_int : ∀ n m n' m', Integrable (fun ω ↦
      a ω * X n m ω * conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (hS_prod_int : ∀ n n' m m', Integrable (fun ω ↦
      conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (hW_indep : IndepFun (fun ω (p : Fin N × Fin M) ↦ W p.1 p.2 ω)
      (fun ω ↦ (a ω, (fun (p : Fin N × Fin M) ↦ X p.1 p.2 ω), (fun n ↦ u n ω))) μ)
    (hXm_indep : IndepFun (fun ω (n : Fin N) ↦ X n m_star ω)
      (fun ω ↦ (a ω,
        (fun (p : Fin N × {m : Fin M // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
        (fun n ↦ u n ω))) μ)
    (ha_indep_u : IndepFun a (fun ω (n : Fin N) ↦ u n ω) μ)
    (hW_mean : ∀ n m, ∫ ω, W n m ω ∂μ = 0)
    (hW_cov : ∀ n n' m m',
      ∫ ω, W n m ω * conj (W n' m' ω) ∂μ =
        if n = n' ∧ m = m' then ((σ ^ 2 : ℝ) : ℂ) else 0)
    (hX_power : ∀ n m, m ≠ m_star → ∫ ω, ‖X n m ω‖ ^ 2 ∂μ = 1)
    (hXm_mean : ∀ n, ∫ ω, X n m_star ω ∂μ = 0)
    (hXm_cov : ∀ n n',
      ∫ ω, X n m_star ω * conj (X n' m_star ω) ∂μ = if n = n' then 1 else 0) :
    peakToSidelobeRatioAt N_G peak μ
      (fun n m ω ↦ singleTargetReceived n₀ v₀ (a ω) (fun i j ↦ X i j ω) (fun i j ↦ W i j ω) n m)
      (fun n m ω ↦ substitutedRef (fun i j ↦ X i j ω) (fun _ ↦ 0) m_star n m) =
    ((∫ ω, knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star (peak.1 + n₀) (peak.2 + v₀) ∂μ) -
      ∑ p ∈ (delayDopplerGrid N_G M).erase peak,
        ∫ ω, knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star (p.1 + n₀) (p.2 + v₀) ∂μ) -
      (((N_G * M : ℕ) : ℝ) - 2) * (σ ^ 2 * ((M - 1 : ℕ) : ℝ) * (N : ℝ)) := by
  have hax0 : ∀ n m n' m', Integrable (fun ω ↦
      a ω * X n m ω * conj (substitutedRef (fun i j ↦ X i j ω) (fun _ ↦ 0) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun _ ↦ 0) m_star n' m') μ := by
    intro n m n' m'
    by_cases hm : m = m_star
    · subst hm; simp
    · by_cases hm' : m' = m_star
      · subst hm'; simp
      · simpa [substitutedRef_ne _ _ hm, substitutedRef_ne _ _ hm'] using hax_int n m n' m'
  have hS0 : ∀ n n' m m', Integrable (fun ω ↦
      conj (substitutedRef (fun i j ↦ X i j ω) (fun _ ↦ 0) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun _ ↦ 0) m_star n' m') μ := by
    intro n n' m m'
    by_cases hm : m = m_star
    · subst hm; simp
    · by_cases hm' : m' = m_star
      · subst hm'; simp
      · simpa [substitutedRef_ne _ _ hm, substitutedRef_ne _ _ hm'] using hS_prod_int n n' m m'
  have hW0 : IndepFun (fun ω (p : Fin N × Fin M) ↦ W p.1 p.2 ω)
      (fun ω ↦ (a ω, (fun (p : Fin N × Fin M) ↦ X p.1 p.2 ω), (fun _ : Fin N ↦ (0 : ℂ)))) μ := by
    have hproj : Measurable (fun t : ℂ × (Fin N × Fin M → ℂ) × (Fin N → ℂ) ↦
        (t.1, t.2.1, fun _ : Fin N ↦ (0 : ℂ))) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_const)
    exact hW_indep.comp measurable_id hproj
  have hXm0 : IndepFun (fun ω (n : Fin N) ↦ X n m_star ω)
      (fun ω ↦ (a ω,
        (fun (p : Fin N × {m : Fin M // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
        (fun _ : Fin N ↦ (0 : ℂ)))) μ := by
    have hproj : Measurable (fun t :
        ℂ × (Fin N × {m : Fin M // m ≠ m_star} → ℂ) × (Fin N → ℂ) ↦
        (t.1, t.2.1, fun _ : Fin N ↦ (0 : ℂ))) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_const)
    exact hXm_indep.comp measurable_id hproj
  have ha0 : IndepFun a (fun (_ : Ω) (_ : Fin N) ↦ (0 : ℂ)) μ :=
    ha_indep_u.comp measurable_id measurable_const
  have h := psr_exact_formula_at hM_even hpeak n₀ v₀ m_star σ a X W (fun _ _ ↦ 0)
    ha_meas hX_meas hW_meas (fun _ ↦ measurable_const) ha_sq_int hX_sq_int hW_int hW_prod_int
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) hXm_int hXm_prod_int hO_int hax0 hS0
    (fun _ _ _ _ ↦ by simp) hW0 hXm0 ha0 hW_mean hW_cov hX_power hXm_mean hXm_cov
  simpa using h

/-- General single-target Proposition 1 (`pro:pro1`, `main.tex:511-514`, `main.tex:1049`): for any
target $(n_0, v_0)$ and peak `peak ∈ delayDopplerGrid N_G M` with $N_G \ge 1$ and even $M \ge 2$,
the zero substitution vector $\bm{u} = \bm{0}_N$ maximizes the delay-Doppler PSR. -/
theorem psr_optimal_zero_at {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N M N_G : ℕ}
    (hNG : 1 ≤ N_G) (hM_even : Even M) (hM_ge : 2 ≤ M)
    {peak : ℤ × ℤ} (hpeak : peak ∈ delayDopplerGrid N_G M)
    (n₀ v₀ : ℤ) (m_star : Fin M) (σ : ℝ)
    (a : Ω → ℂ) (X W : Fin N → Fin M → Ω → ℂ) (u : Fin N → Ω → ℂ)
    (ha_meas : Measurable a)
    (hX_meas : ∀ n m, Measurable (X n m))
    (hW_meas : ∀ n m, Measurable (W n m))
    (hu_meas : ∀ n, Measurable (u n))
    (ha_sq_int : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ)
    (hX_sq_int : ∀ n m, Integrable (fun ω ↦ ‖X n m ω‖ ^ 2) μ)
    (hW_int : ∀ n m, Integrable (W n m) μ)
    (hW_prod_int : ∀ n n' m m', Integrable (fun ω ↦ W n m ω * conj (W n' m' ω)) μ)
    (hu_sq_int : ∀ n, Integrable (fun ω ↦ ‖u n ω‖ ^ 2) μ)
    (hu_prod_int : ∀ n n', Integrable (fun ω ↦ conj (u n ω) * u n' ω) μ)
    (hXm_int : ∀ n, Integrable (X n m_star) μ)
    (hXm_prod_int : ∀ n n', Integrable (fun ω ↦ X n m_star ω * conj (X n' m_star ω)) μ)
    (hO_int : ∀ n_g v, Integrable (fun ω ↦
      knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star n_g v) μ)
    (hax_int : ∀ n m n' m', Integrable (fun ω ↦
      a ω * X n m ω * conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (hS_prod_int : ∀ n n' m m', Integrable (fun ω ↦
      conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (haxu_int : ∀ n m n', m ≠ m_star → Integrable (fun ω ↦
      ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * u n' ω) μ)
    (hW_indep : IndepFun (fun ω (p : Fin N × Fin M) ↦ W p.1 p.2 ω)
      (fun ω ↦ (a ω, (fun (p : Fin N × Fin M) ↦ X p.1 p.2 ω), (fun n ↦ u n ω))) μ)
    (hXm_indep : IndepFun (fun ω (n : Fin N) ↦ X n m_star ω)
      (fun ω ↦ (a ω,
        (fun (p : Fin N × {m : Fin M // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
        (fun n ↦ u n ω))) μ)
    (ha_indep_u : IndepFun a (fun ω (n : Fin N) ↦ u n ω) μ)
    (hW_mean : ∀ n m, ∫ ω, W n m ω ∂μ = 0)
    (hW_cov : ∀ n n' m m',
      ∫ ω, W n m ω * conj (W n' m' ω) ∂μ =
        if n = n' ∧ m = m' then ((σ ^ 2 : ℝ) : ℂ) else 0)
    (hX_power : ∀ n m, m ≠ m_star → ∫ ω, ‖X n m ω‖ ^ 2 ∂μ = 1)
    (hXm_mean : ∀ n, ∫ ω, X n m_star ω ∂μ = 0)
    (hXm_cov : ∀ n n',
      ∫ ω, X n m_star ω * conj (X n' m_star ω) ∂μ = if n = n' then 1 else 0) :
    peakToSidelobeRatioAt N_G peak μ
      (fun n m ω ↦ singleTargetReceived n₀ v₀ (a ω) (fun i j ↦ X i j ω) (fun i j ↦ W i j ω) n m)
      (fun n m ω ↦ substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) ≤
    peakToSidelobeRatioAt N_G peak μ
      (fun n m ω ↦ singleTargetReceived n₀ v₀ (a ω) (fun i j ↦ X i j ω) (fun i j ↦ W i j ω) n m)
      (fun n m ω ↦ substitutedRef (fun i j ↦ X i j ω) (fun _ ↦ 0) m_star n m) := by
  have h1 := psr_exact_formula_at hM_even hpeak n₀ v₀ m_star σ a X W u ha_meas hX_meas hW_meas
    hu_meas ha_sq_int hX_sq_int hW_int hW_prod_int hu_sq_int hu_prod_int hXm_int hXm_prod_int
    hO_int hax_int hS_prod_int haxu_int hW_indep hXm_indep ha_indep_u hW_mean hW_cov hX_power
    hXm_mean hXm_cov
  have h0 := psr_exact_formula_at_zero hM_even hpeak n₀ v₀ m_star σ a X W u ha_meas hX_meas
    hW_meas ha_sq_int hX_sq_int hW_int hW_prod_int hXm_int hXm_prod_int hO_int hax_int hS_prod_int
    hW_indep hXm_indep ha_indep_u hW_mean hW_cov hX_power hXm_mean hXm_cov
  rw [h1, h0]
  have hgrid_ge : (2 : ℝ) ≤ ((N_G * M : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ N_G * M by nlinarith)
  have hcoef : 0 ≤ ((N_G * M : ℕ) : ℝ) - 2 := by linarith
  have hgain : 0 ≤ σ ^ 2 + ∫ ω, ‖a ω‖ ^ 2 ∂μ := by
    have ha_nn : 0 ≤ ∫ ω, ‖a ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    linarith [sq_nonneg σ]
  have hu_nn : 0 ≤ ∑ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hpen : 0 ≤ (((N_G * M : ℕ) : ℝ) - 2) *
      ((σ ^ 2 + ∫ ω, ‖a ω‖ ^ 2 ∂μ) * ∑ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ) :=
    mul_nonneg hcoef (mul_nonneg hgain hu_nn)
  linarith

/-- Proposition 1 (`pro:pro1`, `main.tex:511-514`): among all randomly chosen substitution vectors
$\bm{u} \in \mathbb{C}^N$ satisfying the Appendix A assumptions, the zero vector $\bm{u} = \bm{0}_N$
maximizes the delay-Doppler peak-to-sidelobe ratio, with exact gap
$\mathrm{PSR}(\bm{0}) - \mathrm{PSR}(\bm{u}) = (N_G M - 2)(\sigma^2 + \mathbb{E}[|a|^2])
\sum_n \mathbb{E}[|u_n|^2] \ge 0$. -/
theorem psr_optimal_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N M N_G : ℕ}
    (hNG : 1 ≤ N_G) (hM_even : Even M) (hM_ge : 2 ≤ M)
    (m_star : Fin M) (σ : ℝ)
    (a : Ω → ℂ) (X W : Fin N → Fin M → Ω → ℂ) (u : Fin N → Ω → ℂ)
    (ha_meas : Measurable a)
    (hX_meas : ∀ n m, Measurable (X n m))
    (hW_meas : ∀ n m, Measurable (W n m))
    (hu_meas : ∀ n, Measurable (u n))
    (ha_sq_int : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ)
    (hX_sq_int : ∀ n m, Integrable (fun ω ↦ ‖X n m ω‖ ^ 2) μ)
    (hW_int : ∀ n m, Integrable (W n m) μ)
    (hW_prod_int : ∀ n n' m m', Integrable (fun ω ↦ W n m ω * conj (W n' m' ω)) μ)
    (hu_sq_int : ∀ n, Integrable (fun ω ↦ ‖u n ω‖ ^ 2) μ)
    (hu_prod_int : ∀ n n', Integrable (fun ω ↦ conj (u n ω) * u n' ω) μ)
    (hXm_int : ∀ n, Integrable (X n m_star) μ)
    (hXm_prod_int : ∀ n n', Integrable (fun ω ↦ X n m_star ω * conj (X n' m_star ω)) μ)
    (hO_int : ∀ n_g v, Integrable (fun ω ↦
      knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star n_g v) μ)
    (hax_int : ∀ n m n' m', Integrable (fun ω ↦
      a ω * X n m ω * conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (hS_prod_int : ∀ n n' m m', Integrable (fun ω ↦
      conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (haxu_int : ∀ n m n', m ≠ m_star → Integrable (fun ω ↦
      ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * u n' ω) μ)
    (hW_indep : IndepFun (fun ω (p : Fin N × Fin M) ↦ W p.1 p.2 ω)
      (fun ω ↦ (a ω, (fun (p : Fin N × Fin M) ↦ X p.1 p.2 ω), (fun n ↦ u n ω))) μ)
    (hXm_indep : IndepFun (fun ω (n : Fin N) ↦ X n m_star ω)
      (fun ω ↦ (a ω,
        (fun (p : Fin N × {m : Fin M // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
        (fun n ↦ u n ω))) μ)
    (ha_indep_u : IndepFun a (fun ω (n : Fin N) ↦ u n ω) μ)
    (hW_mean : ∀ n m, ∫ ω, W n m ω ∂μ = 0)
    (hW_cov : ∀ n n' m m',
      ∫ ω, W n m ω * conj (W n' m' ω) ∂μ =
        if n = n' ∧ m = m' then ((σ ^ 2 : ℝ) : ℂ) else 0)
    (hX_power : ∀ n m, m ≠ m_star → ∫ ω, ‖X n m ω‖ ^ 2 ∂μ = 1)
    (hXm_mean : ∀ n, ∫ ω, X n m_star ω ∂μ = 0)
    (hXm_cov : ∀ n n',
      ∫ ω, X n m_star ω * conj (X n' m_star ω) ∂μ = if n = n' then 1 else 0) :
    peakToSidelobeRatio N_G μ
      (fun n m ω ↦ singleTargetReceived 0 0 (a ω) (fun i j ↦ X i j ω) (fun i j ↦ W i j ω) n m)
      (fun n m ω ↦ substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) ≤
    peakToSidelobeRatio N_G μ
      (fun n m ω ↦ singleTargetReceived 0 0 (a ω) (fun i j ↦ X i j ω) (fun i j ↦ W i j ω) n m)
      (fun n m ω ↦ substitutedRef (fun i j ↦ X i j ω) (fun _ ↦ 0) m_star n m) := by
  simpa [peakToSidelobeRatio_def] using
    psr_optimal_zero_at hNG hM_even hM_ge (zero_mem_delayDopplerGrid hNG hM_ge) 0 0 m_star σ
      a X W u ha_meas hX_meas hW_meas hu_meas ha_sq_int hX_sq_int hW_int hW_prod_int hu_sq_int
      hu_prod_int hXm_int hXm_prod_int hO_int hax_int hS_prod_int haxu_int hW_indep hXm_indep
      ha_indep_u hW_mean hW_cov hX_power hXm_mean hXm_cov

/-- Strict uniqueness of zero substitution when $N_G M \ge 3$ and
$\sigma^2 + \mathbb{E}[|a|^2] > 0$: $\mathrm{PSR}(\bm{u}) = \mathrm{PSR}(\bm{0})$ if and only if
$\mathbb{E}[|u_n|^2] = 0$ for every subcarrier $n$. -/
theorem psr_strictly_optimal_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N M N_G : ℕ}
    (hNG : 1 ≤ N_G) (hM_even : Even M) (hM_ge : 2 ≤ M) (hgrid : 3 ≤ N_G * M)
    (m_star : Fin M) (σ : ℝ)
    (a : Ω → ℂ) (X W : Fin N → Fin M → Ω → ℂ) (u : Fin N → Ω → ℂ)
    (hpos : 0 < σ ^ 2 + ∫ ω, ‖a ω‖ ^ 2 ∂μ)
    (ha_meas : Measurable a)
    (hX_meas : ∀ n m, Measurable (X n m))
    (hW_meas : ∀ n m, Measurable (W n m))
    (hu_meas : ∀ n, Measurable (u n))
    (ha_sq_int : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ)
    (hX_sq_int : ∀ n m, Integrable (fun ω ↦ ‖X n m ω‖ ^ 2) μ)
    (hW_int : ∀ n m, Integrable (W n m) μ)
    (hW_prod_int : ∀ n n' m m', Integrable (fun ω ↦ W n m ω * conj (W n' m' ω)) μ)
    (hu_sq_int : ∀ n, Integrable (fun ω ↦ ‖u n ω‖ ^ 2) μ)
    (hu_prod_int : ∀ n n', Integrable (fun ω ↦ conj (u n ω) * u n' ω) μ)
    (hXm_int : ∀ n, Integrable (X n m_star) μ)
    (hXm_prod_int : ∀ n n', Integrable (fun ω ↦ X n m_star ω * conj (X n' m_star ω)) μ)
    (hO_int : ∀ n_g v, Integrable (fun ω ↦
      knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star n_g v) μ)
    (hax_int : ∀ n m n' m', Integrable (fun ω ↦
      a ω * X n m ω * conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (hS_prod_int : ∀ n n' m m', Integrable (fun ω ↦
      conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) *
        substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n' m') μ)
    (haxu_int : ∀ n m n', m ≠ m_star → Integrable (fun ω ↦
      ((‖a ω‖ ^ 2 : ℝ) : ℂ) * ((‖X n m ω‖ ^ 2 : ℝ) : ℂ) * u n' ω) μ)
    (hW_indep : IndepFun (fun ω (p : Fin N × Fin M) ↦ W p.1 p.2 ω)
      (fun ω ↦ (a ω, (fun (p : Fin N × Fin M) ↦ X p.1 p.2 ω), (fun n ↦ u n ω))) μ)
    (hXm_indep : IndepFun (fun ω (n : Fin N) ↦ X n m_star ω)
      (fun ω ↦ (a ω,
        (fun (p : Fin N × {m : Fin M // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
        (fun n ↦ u n ω))) μ)
    (ha_indep_u : IndepFun a (fun ω (n : Fin N) ↦ u n ω) μ)
    (hW_mean : ∀ n m, ∫ ω, W n m ω ∂μ = 0)
    (hW_cov : ∀ n n' m m',
      ∫ ω, W n m ω * conj (W n' m' ω) ∂μ =
        if n = n' ∧ m = m' then ((σ ^ 2 : ℝ) : ℂ) else 0)
    (hX_power : ∀ n m, m ≠ m_star → ∫ ω, ‖X n m ω‖ ^ 2 ∂μ = 1)
    (hXm_mean : ∀ n, ∫ ω, X n m_star ω ∂μ = 0)
    (hXm_cov : ∀ n n',
      ∫ ω, X n m_star ω * conj (X n' m_star ω) ∂μ = if n = n' then 1 else 0) :
    (peakToSidelobeRatio N_G μ
        (fun n m ω ↦ singleTargetReceived 0 0 (a ω) (fun i j ↦ X i j ω) (fun i j ↦ W i j ω) n m)
        (fun n m ω ↦ substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m) =
      peakToSidelobeRatio N_G μ
        (fun n m ω ↦ singleTargetReceived 0 0 (a ω) (fun i j ↦ X i j ω) (fun i j ↦ W i j ω) n m)
        (fun n m ω ↦ substitutedRef (fun i j ↦ X i j ω) (fun _ ↦ 0) m_star n m)) ↔
      ∀ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ = 0 := by
  have h1 := psr_exact_formula hNG hM_even hM_ge m_star σ a X W u ha_meas hX_meas hW_meas
    hu_meas ha_sq_int hX_sq_int hW_int hW_prod_int hu_sq_int hu_prod_int hXm_int hXm_prod_int
    hO_int hax_int hS_prod_int haxu_int hW_indep hXm_indep ha_indep_u hW_mean hW_cov hX_power
    hXm_mean hXm_cov
  have h0 := psr_exact_formula_at_zero hM_even (zero_mem_delayDopplerGrid hNG hM_ge) 0 0 m_star σ
    a X W u ha_meas hX_meas hW_meas ha_sq_int hX_sq_int hW_int hW_prod_int hXm_int hXm_prod_int
    hO_int hax_int hS_prod_int hW_indep hXm_indep ha_indep_u hW_mean hW_cov hX_power hXm_mean
    hXm_cov
  rw [peakToSidelobeRatio_def] at h1
  simp only [peakToSidelobeRatio_def, add_zero] at h0 ⊢
  rw [h1, h0]
  have hcoef : (0 : ℝ) < ((N_G * M : ℕ) : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ ((N_G * M : ℕ) : ℝ) := by exact_mod_cast hgrid
    linarith
  constructor
  · intro heq
    have hpen0 : (((N_G * M : ℕ) : ℝ) - 2) *
        ((σ ^ 2 + ∫ ω, ‖a ω‖ ^ 2 ∂μ) * ∑ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ) = 0 := by linarith
    have hsum0 : ∑ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ = 0 := by
      rcases mul_eq_zero.mp hpen0 with hc | hrest
      · linarith
      · rcases mul_eq_zero.mp hrest with hg | hs
        · linarith
        · exact hs
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _).mp hsum0 |> fun h n ↦ h n (Finset.mem_univ n)
  · intro hall
    have hsum0 : ∑ n : Fin N, ∫ ω, ‖u n ω‖ ^ 2 ∂μ = 0 :=
      Finset.sum_eq_zero fun n _ ↦ hall n
    rw [hsum0, mul_zero, mul_zero, sub_zero]

end Papers.arxiv_2411_05531

end
