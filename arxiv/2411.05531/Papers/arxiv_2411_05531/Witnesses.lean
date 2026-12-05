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

public import Papers.arxiv_2411_05531.PsrOptimality
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Non-Vacuity Witnesses and Appendix A Errata Counterexamples

Constructs concrete, non-degenerate finite product probability spaces establishing:
1. Joint non-vacuity of all standing hypotheses of Proposition 1 (`expected_matchedFilter_norm_sq`,
   `psr_exact_formula`, `psr_optimal_zero`, and `psr_strictly_optimal_zero`).
2. A standard-Lean-axioms disproof of the literal coefficient $-(N_G M - 1)$ in the Appendix A
   PSR display (`main.tex:1146-1147`), where the exact coefficient is $-(N_G M - 2)$.
3. A standard-Lean-axioms counterexample to the off-diagonal zero-correlation claim in
   Eq. `equ:sum_smk` (`main.tex:1094-1100`) when multiple unitary pilot packets are present.

## Main declarations

* `Papers.arxiv_2411_05531.psr_appendix_formula_counterexample`: concrete probability space
  with $N = 2, N_G = 2, M = 2$ ($N_G M = 4$) satisfying all Appendix A standing hypotheses,
  witnessing strict optimality $\mathrm{PSR}(\bm{u}) < \mathrm{PSR}(\bm{0})$ and disproving the
  literal $-(N_G M - 1)$ formula at `main.tex:1146-1147`.
* `Papers.arxiv_2411_05531.sum_smk_pilot_counterexample`: concrete counterexample to
  Eq. `equ:sum_smk` (`main.tex:1094-1100`) for two unitary pilot columns $m = 0 \neq 1 = m'$.

## Source correspondence

* Appendix A (`sec:APPA`, `main.tex:1094-1100`, `main.tex:1146-1147`), `arXiv:2411.05531v1`.
-/

public section

namespace Papers.arxiv_2411_05531

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal

/-- Fair Rademacher probability measure on `Bool`. -/
private noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin := by
  constructor
  simp only [fairCoin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.inv_two_add_inv_two

private def radSign (b : Bool) : ℂ := if b then 1 else -1

private lemma integral_radSign_fairCoin : ∫ b, radSign b ∂fairCoin = 0 := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  rw [integral_fintype Integrable.of_finite]
  have htrue : fairCoin.real {true} = (2 : ℝ)⁻¹ := by
    simp [Measure.real, fairCoin]
  have hfalse : fairCoin.real {false} = (2 : ℝ)⁻¹ := by
    simp [Measure.real, fairCoin]
  simp [htrue, hfalse, radSign]

private lemma norm_sq_radSign (b : Bool) : ‖radSign b‖ ^ 2 = 1 := by
  cases b <;> simp [radSign]

private lemma integral_pi_coord_radSign {K : ℕ} (i : Fin K) :
    let _ : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
    ∫ ω : Fin K → Bool, radSign (ω i) ∂(Measure.pi fun _ ↦ fairCoin) = 0 := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  let f : Fin K → Bool → ℂ := fun k b ↦ if k = i then radSign b else 1
  have hprod : ∀ ω : Fin K → Bool, radSign (ω i) = ∏ k : Fin K, f k (ω k) := by
    intro ω
    rw [Finset.prod_eq_single i]
    · simp [f]
    · intro k _ hki; simp [f, hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hprod]
  rw [MeasureTheory.integral_fintype_prod_eq_prod f]
  rw [Finset.prod_eq_zero (Finset.mem_univ i)]
  simp [f, integral_radSign_fairCoin]

private lemma integral_pi_coord_mul_conj_radSign {K : ℕ} (i j : Fin K) :
    let _ : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
    ∫ ω : Fin K → Bool, radSign (ω i) * conj (radSign (ω j)) ∂(Measure.pi fun _ ↦ fairCoin) =
      if i = j then 1 else 0 := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  split_ifs with hij
  · subst hij
    have h1 : ∀ ω : Fin K → Bool, radSign (ω i) * conj (radSign (ω i)) = 1 := by
      intro ω
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_sq_radSign]
      simp
    simp_rw [h1]
    simp
  · have hpi : iIndepFun (fun (k : Fin K) (ω : Fin K → Bool) ↦ ω k)
        (Measure.pi fun _ ↦ fairCoin) :=
      iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    have hind : IndepFun (fun ω : Fin K → Bool ↦ radSign (ω i))
        (fun ω : Fin K → Bool ↦ conj (radSign (ω j))) (Measure.pi fun _ ↦ fairCoin) :=
      (hpi.indepFun hij).comp (measurable_of_countable radSign)
        (Complex.continuous_conj.measurable.comp (measurable_of_countable radSign))
    have hm1 : AEStronglyMeasurable (fun ω : Fin K → Bool ↦ radSign (ω i))
        (Measure.pi fun _ ↦ fairCoin) :=
      ((measurable_of_countable radSign).comp (measurable_pi_apply i)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun ω : Fin K → Bool ↦ conj (radSign (ω j)))
        (Measure.pi fun _ ↦ fairCoin) :=
      ((Complex.continuous_conj.measurable.comp (measurable_of_countable radSign)).comp
        (measurable_pi_apply j)).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hm1 hm2, integral_pi_coord_radSign i, zero_mul]

/-- Joint non-vacuity witness for Proposition 1 and disproof of the literal Appendix A PSR formula
(`main.tex:1146-1147`): there exists a concrete probability space with $N = 2, N_G = 2, M = 2$
($N_G M = 4$), one unitary pilot column $X_{n, 0} = 1$, one zero-mean unit-variance failed data
column $X_{n, 1}$ ($m^* = 1$), zero-mean unit-variance channel gain $a$ and i.i.d. AWGN $W$
($\sigma = 1$), and nonzero substitution $u_n = 1$, satisfying **all** standing independence,
mean, covariance, and unit-power hypotheses of Appendix A, such that:
1. $\mathrm{PSR}(\bm{u}) < \mathrm{PSR}(\bm{0})$ (witnessing strict optimality in Proposition 1);
2. $\mathrm{PSR}(\bm{u})$ strictly disagrees with the literal Appendix A display using coefficient
   $-(N_G M - 1)$ instead of $-(N_G M - 2)$. -/
theorem psr_appendix_formula_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (a : Ω → ℂ) (X W : Fin 2 → Fin 2 → Ω → ℂ) (u : Fin 2 → Ω → ℂ),
      let m_star : Fin 2 := 1
      let σ : ℝ := 1
      let N_G : ℕ := 2
      let Y := fun n m ω ↦
        singleTargetReceived 0 0 (a ω) (fun i j ↦ X i j ω) (fun i j ↦ W i j ω) n m
      let S_u := fun n m ω ↦ substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m
      let S_0 := fun n m ω ↦ substitutedRef (fun i j ↦ X i j ω) (fun _ ↦ 0) m_star n m
      let O_diff := (∫ ω, knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star 0 0 ∂μ) -
        ∑ p ∈ (delayDopplerGrid N_G 2).erase (0, 0),
          ∫ ω, knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star p.1 p.2 ∂μ
      -- All Appendix A standing assumptions hold:
      (∀ n ω, X n 0 ω = 1) ∧
      (∀ n, ∫ ω, X n m_star ω ∂μ = 0) ∧
      (∀ n n', ∫ ω, X n m_star ω * conj (X n' m_star ω) ∂μ = if n = n' then 1 else 0) ∧
      (∫ ω, a ω ∂μ = 0 ∧ ∫ ω, ‖a ω‖ ^ 2 ∂μ = 1) ∧
      (∀ n m, ∫ ω, W n m ω ∂μ = 0) ∧
      (∀ n n' m m', ∫ ω, W n m ω * conj (W n' m' ω) ∂μ =
        if n = n' ∧ m = m' then ((σ ^ 2 : ℝ) : ℂ) else 0) ∧
      IndepFun (fun ω (p : Fin 2 × Fin 2) ↦ W p.1 p.2 ω)
        (fun ω ↦ (a ω, (fun (p : Fin 2 × Fin 2) ↦ X p.1 p.2 ω), (fun n ↦ u n ω))) μ ∧
      IndepFun (fun ω (n : Fin 2) ↦ X n m_star ω)
        (fun ω ↦ (a ω,
          (fun (p : Fin 2 × {m : Fin 2 // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
          (fun n ↦ u n ω))) μ ∧
      IndepFun a (fun ω (n : Fin 2) ↦ u n ω) μ ∧
      -- Integrability of matched-filter squared magnitudes at every grid point:
      (∀ n_g v, Integrable (fun ω ↦
        ‖matchedFilterOutput (fun n m ↦ Y n m ω) (fun n m ↦ S_u n m ω) n_g v‖ ^ 2) μ) ∧
      (∀ n_g v, Integrable (fun ω ↦
        ‖matchedFilterOutput (fun n m ↦ Y n m ω) (fun n m ↦ S_0 n m ω) n_g v‖ ^ 2) μ) ∧
      -- Strict optimality of zero substitution (Proposition 1):
      peakToSidelobeRatio N_G μ Y S_u < peakToSidelobeRatio N_G μ Y S_0 ∧
      -- Disproof of literal Appendix A formula with (N_G * M - 1) at main.tex:1146-1147:
      peakToSidelobeRatio N_G μ Y S_u ≠
        O_diff - (((N_G * 2 : ℕ) : ℝ) - 1) * (σ ^ 2 * ((2 - 1 : ℕ) : ℝ) * (2 : ℝ)) -
          (((N_G * 2 : ℕ) : ℝ) - 1) *
            ((σ ^ 2 + ∫ ω, ‖a ω‖ ^ 2 ∂μ) * ∑ n : Fin 2, ∫ ω, ‖u n ω‖ ^ 2 ∂μ) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  let μ : Measure (Fin 7 → Bool) := Measure.pi fun _ ↦ fairCoin
  let a : (Fin 7 → Bool) → ℂ := fun ω ↦ radSign (ω 0)
  let X : Fin 2 → Fin 2 → (Fin 7 → Bool) → ℂ := fun n m ω ↦
    if m = 0 then 1 else radSign (ω ⟨1 + n.val, by omega⟩)
  let W : Fin 2 → Fin 2 → (Fin 7 → Bool) → ℂ := fun n m ω ↦
    radSign (ω ⟨3 + 2 * m.val + n.val, by omega⟩)
  let u : Fin 2 → (Fin 7 → Bool) → ℂ := fun _ _ ↦ 1
  let m_star : Fin 2 := 1
  have hpi : iIndepFun (fun (k : Fin 7) (ω : Fin 7 → Bool) ↦ ω k) μ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hW_indep : ∀ (c : ℂ),
      IndepFun (fun ω (p : Fin 2 × Fin 2) ↦ W p.1 p.2 ω)
        (fun ω ↦ (a ω, (fun (p : Fin 2 × Fin 2) ↦ X p.1 p.2 ω), (fun _ : Fin 2 ↦ c))) μ := by
    intro c
    let S1 : Finset (Fin 7) := {3, 4, 5, 6}
    let S2 : Finset (Fin 7) := {0, 1, 2}
    have hdisj : Disjoint S1 S2 := by decide
    have hind := hpi.indepFun_finset S1 S2 hdisj (fun k ↦ measurable_pi_apply k)
    let φ1 : (S1 → Bool) → (Fin 2 × Fin 2 → ℂ) := fun f p ↦
      radSign (f ⟨⟨3 + 2 * p.2.val + p.1.val, by omega⟩, by
        have hp1 := p.1.isLt; have hp2 := p.2.isLt
        simp only [S1, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega⟩)
    let φ2 : (S2 → Bool) → (ℂ × (Fin 2 × Fin 2 → ℂ) × (Fin 2 → ℂ)) := fun f ↦
      (radSign (f ⟨0, by decide⟩),
       (fun p ↦ if p.2 = 0 then 1 else radSign (f ⟨⟨1 + p.1.val, by omega⟩, by
         have hp1 := p.1.isLt
         simp only [S2, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
         omega⟩)),
       fun _ ↦ c)
    exact hind.comp (measurable_of_countable φ1) (measurable_of_countable φ2)
  have hXm_indep : ∀ (c : ℂ),
      IndepFun (fun ω (n : Fin 2) ↦ X n m_star ω)
        (fun ω ↦ (a ω,
          (fun (p : Fin 2 × {m : Fin 2 // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
          (fun _ : Fin 2 ↦ c))) μ := by
    intro c
    let S1 : Finset (Fin 7) := {1, 2}
    let S2 : Finset (Fin 7) := {0}
    have hdisj : Disjoint S1 S2 := by decide
    have hind := hpi.indepFun_finset S1 S2 hdisj (fun k ↦ measurable_pi_apply k)
    let φ1 : (S1 → Bool) → (Fin 2 → ℂ) := fun f n ↦
      radSign (f ⟨⟨1 + n.val, by omega⟩, by
        have hn := n.isLt
        simp only [S1, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega⟩)
    let φ2 : (S2 → Bool) →
        (ℂ × (Fin 2 × {m : Fin 2 // m ≠ m_star} → ℂ) × (Fin 2 → ℂ)) := fun f ↦
      (radSign (f ⟨0, by decide⟩), (fun _ ↦ 1), fun _ ↦ c)
    have hcomp := hind.comp (measurable_of_countable φ1) (measurable_of_countable φ2)
    have hL : (φ1 ∘ fun ω (i : S1) ↦ ω i.1) = (fun ω (n : Fin 2) ↦ X n m_star ω) := by
      ext ω n; simp [Function.comp_apply, φ1, X, m_star]
    have hR : (φ2 ∘ fun ω (i : S2) ↦ ω i.1) =
        (fun ω ↦ (a ω,
          (fun (p : Fin 2 × {m : Fin 2 // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
          (fun _ : Fin 2 ↦ c))) := by
      ext ω : 1
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      ext p
      have hp0 : p.2.1 = 0 := by
        have hlt := p.2.1.isLt
        have hne : p.2.1.val ≠ 1 := fun h ↦ p.2.2 (Fin.ext h)
        exact Fin.ext (by omega)
      simp [φ2, X, hp0]
    rwa [hL, hR] at hcomp
  have ha_indep_const : ∀ (c : ℂ),
      IndepFun a (fun (_ : Fin 7 → Bool) (_ : Fin 2) ↦ c) μ := by
    intro c
    have h01 : IndepFun (fun ω : Fin 7 → Bool ↦ ω 0) (fun ω : Fin 7 → Bool ↦ ω 1) μ :=
      hpi.indepFun (by decide : (0 : Fin 7) ≠ 1)
    exact h01.comp (measurable_of_countable radSign) measurable_const
  have hW_cov : ∀ n n' m m',
      ∫ ω, W n m ω * conj (W n' m' ω) ∂μ =
        if n = n' ∧ m = m' then (((1 : ℝ) ^ 2 : ℝ) : ℂ) else 0 := by
    intro n n' m m'
    have h := integral_pi_coord_mul_conj_radSign (K := 7)
      ⟨3 + 2 * m.val + n.val, by omega⟩ ⟨3 + 2 * m'.val + n'.val, by omega⟩
    have hiff : (⟨3 + 2 * m.val + n.val, by omega⟩ : Fin 7) =
        ⟨3 + 2 * m'.val + n'.val, by omega⟩ ↔ n = n' ∧ m = m' := by
      constructor
      · intro heq
        have hv : 3 + 2 * m.val + n.val = 3 + 2 * m'.val + n'.val := congrArg Fin.val heq
        have hn := n.isLt; have hn' := n'.isLt; have hm := m.isLt; have hm' := m'.isLt
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · rintro ⟨rfl, rfl⟩; rfl
    simpa [W, μ, hiff] using h
  have hXm_cov : ∀ n n',
      ∫ ω, X n m_star ω * conj (X n' m_star ω) ∂μ = if n = n' then 1 else 0 := by
    intro n n'
    have h := integral_pi_coord_mul_conj_radSign (K := 7)
      ⟨1 + n.val, by omega⟩ ⟨1 + n'.val, by omega⟩
    have hiff : (⟨1 + n.val, by omega⟩ : Fin 7) = ⟨1 + n'.val, by omega⟩ ↔ n = n' := by
      constructor
      · intro heq
        have hv : 1 + n.val = 1 + n'.val := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · rintro rfl; rfl
    simpa [X, m_star, μ, hiff] using h
  have hpsr_const : ∀ (c : ℂ),
      peakToSidelobeRatio 2 μ
        (fun n m ω ↦ singleTargetReceived 0 0 (a ω) (fun i j ↦ X i j ω) (fun i j ↦ W i j ω) n m)
        (fun n m ω ↦ substitutedRef (fun i j ↦ X i j ω) (fun _ ↦ c) m_star n m) =
      ((∫ ω, knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star 0 0 ∂μ) -
        ∑ p ∈ (delayDopplerGrid 2 2).erase (0, 0),
          ∫ ω, knownSignalPower (a ω) (fun n m ↦ X n m ω) m_star p.1 p.2 ∂μ) -
        (((2 * 2 : ℕ) : ℝ) - 2) * ((1 : ℝ) ^ 2 * ((2 - 1 : ℕ) : ℝ) * (2 : ℝ)) -
        (((2 * 2 : ℕ) : ℝ) - 2) *
          (((1 : ℝ) ^ 2 + ∫ ω, ‖a ω‖ ^ 2 ∂μ) * ∑ _ : Fin 2, ∫ _ : Fin 7 → Bool, ‖c‖ ^ 2 ∂μ) := by
    intro c
    exact psr_exact_formula (N := 2) (M := 2) (N_G := 2) (by decide) ⟨1, rfl⟩ (by decide)
      m_star 1 a X W (fun _ _ ↦ c)
      (measurable_of_countable a) (fun n m ↦ measurable_of_countable (X n m))
      (fun n m ↦ measurable_of_countable (W n m)) (fun _ ↦ measurable_const)
      Integrable.of_finite (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ ↦ Integrable.of_finite) (fun _ _ _ _ ↦ Integrable.of_finite)
      (fun _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
      (fun _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ ↦ Integrable.of_finite) (fun _ _ _ _ ↦ Integrable.of_finite)
      (fun _ _ _ _ ↦ Integrable.of_finite) (fun _ _ _ _ ↦ Integrable.of_finite)
      (hW_indep c) (hXm_indep c) (ha_indep_const c)
      (fun n m ↦ integral_pi_coord_radSign (K := 7) ⟨3 + 2 * m.val + n.val, by omega⟩)
      hW_cov
      (fun n m hm ↦ by
        have hm0 : m = 0 := by
          have hlt := m.isLt
          have hne : m.val ≠ 1 := fun h ↦ hm (Fin.ext h)
          exact Fin.ext (by omega)
        simp [X, hm0])
      (fun n ↦ by
        simpa [X, m_star] using integral_pi_coord_radSign (K := 7) ⟨1 + n.val, by omega⟩)
      hXm_cov
  have hpsr_u := hpsr_const 1
  have hpsr_0 := hpsr_const 0
  have ha_sq : ∫ ω, ‖a ω‖ ^ 2 ∂μ = 1 := by simp [a, norm_sq_radSign]
  have hu_sq : ∑ n : Fin 2, ∫ ω, ‖u n ω‖ ^ 2 ∂μ = 2 := by simp [u]
  have h0_sq : ∑ _ : Fin 2, ∫ _ : Fin 7 → Bool, ‖(0 : ℂ)‖ ^ 2 ∂μ = 0 := by simp
  refine ⟨Fin 7 → Bool, inferInstance, μ, inferInstance, a, X, W, u, ?_⟩
  refine ⟨fun n ω ↦ by simp [X],
    fun n ↦ by simpa [X, m_star] using integral_pi_coord_radSign (K := 7) ⟨1 + n.val, by omega⟩,
    hXm_cov, ⟨integral_pi_coord_radSign (K := 7) 0, ha_sq⟩,
    fun n m ↦ integral_pi_coord_radSign (K := 7) ⟨3 + 2 * m.val + n.val, by omega⟩,
    hW_cov, hW_indep 1, hXm_indep 1, ha_indep_const 1,
    fun _ _ ↦ Integrable.of_finite, fun _ _ ↦ Integrable.of_finite, ?_, ?_⟩
  · rw [hpsr_u, hpsr_0, ha_sq, hu_sq, h0_sq]
    norm_num
  · rw [hpsr_u, ha_sq, hu_sq]
    dsimp only [m_star]
    intro heq
    linarith

/-- Counterexample to Eq. `equ:sum_smk` (`main.tex:1094-1100`): with $N = 2$ subcarriers, even
$M = 4$ OFDM symbols ($M_p = 2$ unitary pilot columns $m \in \{0, 1\}$ with $X_{n, m} = 1$ and
$M_d = 2$ independent zero-mean unit-variance data columns $m \in \{2, 3\}$), and failed data
packet $m^* = 3 \ge M_p$, all standing assumptions of Section II and Appendix A hold, yet for the
distinct pilot columns $m_0 = 0 \neq 1 = m_1$ and every subcarrier $n$,
$\mathbb{E}[S_{n, m_0} S^*_{n, m_1}] = 1 \neq 0$. -/
theorem sum_smk_pilot_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Fin 2 → Fin 4 → Ω → ℂ) (u : Fin 2 → Ω → ℂ) (m_star m₀ m₁ : Fin 4),
      Even (4 : ℕ) ∧
      2 ≤ m_star.val ∧
      -- Unitary pilot columns m = 0, 1:
      (∀ n ω, X n 0 ω = 1 ∧ X n 1 ω = 1) ∧
      -- Zero-mean unit-variance data columns m = 2, 3:
      (∀ n (m : Fin 4), 2 ≤ m.val → ∫ ω, X n m ω ∂μ = 0 ∧ ∫ ω, ‖X n m ω‖ ^ 2 ∂μ = 1) ∧
      -- Orthonormal covariance on the failed data column m_star:
      (∀ n n', ∫ ω, X n m_star ω * conj (X n' m_star ω) ∂μ = if n = n' then 1 else 0) ∧
      -- Independence of the failed data column from all other columns and substitution u:
      IndepFun (fun ω (n : Fin 2) ↦ X n m_star ω)
        (fun ω ↦ ((fun (p : Fin 2 × {m : Fin 4 // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
          (fun n ↦ u n ω))) μ ∧
      m₀ ≠ m₁ ∧
      ∀ n : Fin 2,
        ∫ ω, substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m₀ *
          conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n m₁) ∂μ ≠ 0 := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  let μ : Measure (Fin 4 → Bool) := Measure.pi fun _ ↦ fairCoin
  let m_star : Fin 4 := 3
  let X : Fin 2 → Fin 4 → (Fin 4 → Bool) → ℂ := fun n m ω ↦
    if m.val < 2 then 1
    else if m.val = 2 then radSign (ω ⟨n.val, by omega⟩)
    else radSign (ω ⟨2 + n.val, by omega⟩)
  let u : Fin 2 → (Fin 4 → Bool) → ℂ := fun _ _ ↦ 0
  have hpi : iIndepFun (fun (k : Fin 4) (ω : Fin 4 → Bool) ↦ ω k) μ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hdata_mean_pow : ∀ n (m : Fin 4), 2 ≤ m.val →
      ∫ ω, X n m ω ∂μ = 0 ∧ ∫ ω, ‖X n m ω‖ ^ 2 ∂μ = 1 := by
    intro n m hm
    by_cases hm2 : m.val = 2
    · constructor
      · simpa [X, hm2] using integral_pi_coord_radSign (K := 4) ⟨n.val, by omega⟩
      · have h1 : ∀ ω, ‖X n m ω‖ ^ 2 = 1 := fun ω ↦ by simp [X, hm2, norm_sq_radSign]
        simp [h1]
    · have hm3 : m.val = 3 := by have := m.isLt; omega
      constructor
      · simpa [X, hm3] using integral_pi_coord_radSign (K := 4) ⟨2 + n.val, by omega⟩
      · have h1 : ∀ ω, ‖X n m ω‖ ^ 2 = 1 := fun ω ↦ by simp [X, hm3, norm_sq_radSign]
        simp [h1]
  have hXm_cov : ∀ n n',
      ∫ ω, X n m_star ω * conj (X n' m_star ω) ∂μ = if n = n' then 1 else 0 := by
    intro n n'
    have h := integral_pi_coord_mul_conj_radSign (K := 4)
      ⟨2 + n.val, by omega⟩ ⟨2 + n'.val, by omega⟩
    have hiff : (⟨2 + n.val, by omega⟩ : Fin 4) = ⟨2 + n'.val, by omega⟩ ↔ n = n' := by
      constructor
      · intro heq
        have hv : 2 + n.val = 2 + n'.val := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · rintro rfl; rfl
    simpa [X, m_star, μ, hiff] using h
  have hXm_indep :
      IndepFun (fun ω (n : Fin 2) ↦ X n m_star ω)
        (fun ω ↦ ((fun (p : Fin 2 × {m : Fin 4 // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
          (fun n ↦ u n ω))) μ := by
    let S1 : Finset (Fin 4) := {2, 3}
    let S2 : Finset (Fin 4) := {0, 1}
    have hdisj : Disjoint S1 S2 := by decide
    have hind := hpi.indepFun_finset S1 S2 hdisj (fun k ↦ measurable_pi_apply k)
    let φ1 : (S1 → Bool) → (Fin 2 → ℂ) := fun f n ↦
      radSign (f ⟨⟨2 + n.val, by omega⟩, by
        have hn := n.isLt
        simp only [S1, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega⟩)
    let φ2 : (S2 → Bool) →
        ((Fin 2 × {m : Fin 4 // m ≠ m_star} → ℂ) × (Fin 2 → ℂ)) := fun f ↦
      ((fun p ↦ if p.2.1.val < 2 then 1 else radSign (f ⟨⟨p.1.val, by omega⟩, by
          have hp1 := p.1.isLt
          simp only [S2, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega⟩)),
       fun _ ↦ 0)
    have hcomp := hind.comp (measurable_of_countable φ1) (measurable_of_countable φ2)
    have hL : (φ1 ∘ fun ω (i : S1) ↦ ω i.1) = (fun ω (n : Fin 2) ↦ X n m_star ω) := by
      ext ω n; simp [Function.comp_apply, φ1, X, m_star]
    have hR : (φ2 ∘ fun ω (i : S2) ↦ ω i.1) =
        (fun ω ↦ ((fun (p : Fin 2 × {m : Fin 4 // m ≠ m_star}) ↦ X p.1 p.2.1 ω),
          (fun n ↦ u n ω))) := by
      ext ω : 1
      refine Prod.ext ?_ rfl
      ext p
      by_cases hlt : p.2.1.val < 2
      · have hle : p.2.1.val ≤ 1 := by omega
        simp [φ2, X, hle]
      · have hm2 : p.2.1.val = 2 := by
          have h4 := p.2.1.isLt
          have hne3 : p.2.1.val ≠ 3 := fun h ↦ p.2.2 (Fin.ext h)
          omega
        simp [φ2, X, hm2]
    rwa [hL, hR] at hcomp
  refine ⟨Fin 4 → Bool, inferInstance, μ, inferInstance, X, u, m_star, 0, 1,
    ⟨2, rfl⟩, by decide, fun _ _ ↦ ⟨by simp [X], by simp [X]⟩,
    hdata_mean_pow, hXm_cov, hXm_indep, by decide, ?_⟩
  intro n
  have h1 : ∀ ω, substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n 0 *
      conj (substitutedRef (fun i j ↦ X i j ω) (fun i ↦ u i ω) m_star n 1) = (1 : ℂ) := fun ω ↦ by
    simp [substitutedRef_def, X, m_star]
  simp_rw [h1]
  rw [integral_const, probReal_univ, one_smul]
  exact one_ne_zero

end Papers.arxiv_2411_05531

end
