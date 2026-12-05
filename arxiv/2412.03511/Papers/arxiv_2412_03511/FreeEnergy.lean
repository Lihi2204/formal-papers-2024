module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03511.Defs

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Free-Energy Concentration, Monotonicity, and Critical Inverse Temperature $\beta_c$

Foundational properties (under standard Lean axioms) of the partition function $Z_N(\beta)$,
expected normalized free energy $\frac{1}{N}\mathbb{E}\log Z_N(\beta)$, and static
replica-symmetry-breaking threshold $\beta_c$ for Ahmed El Alaoui, *Near-optimal shattering in the
Ising pure $p$-spin and rarity of solutions returned by stable algorithms* (`arXiv:2412.03511`,
Section 1, lines 140–152, and Section 2, lines 277–282).

## Main declarations

- `Papers.arxiv_2412_03511.lipschitzWith_log_partitionFn`,
  `Papers.arxiv_2412_03511.integrable_log_partitionFn`,
  `Papers.arxiv_2412_03511.measureReal_log_partitionFn_sub_freeEnergy_ge_le`,
  `Papers.arxiv_2412_03511.measureReal_freeEnergy_sub_log_partitionFn_ge_le`,
  `Papers.arxiv_2412_03511.measureReal_abs_log_partitionFn_sub_freeEnergy_ge_le`:
  Lipschitz continuity, Gaussian integrability, and sub-Gaussian tail bounds for $\log Z_N(\beta)$.
- `Papers.arxiv_2412_03511.integral_exp_mul_hamiltonian`,
  `Papers.arxiv_2412_03511.integral_partitionFn`,
  `Papers.arxiv_2412_03511.freeEnergy_le_annealed`,
  `Papers.arxiv_2412_03511.freeEnergy_le_sqrt_two_log_two`:
  annealed partition function expectation, Jensen annealed upper bound, and fractional-moment
  upper bound.
- `Papers.arxiv_2412_03511.hasDerivAt_freeEnergy`,
  `Papers.arxiv_2412_03511.deriv_freeEnergy_eq`,
  `Papers.arxiv_2412_03511.monotoneOn_freeEnergy`,
  `Papers.arxiv_2412_03511.antitoneOn_freeEnergy_sub_annealed`,
  `Papers.arxiv_2412_03511.hasAnnealedFreeEnergyLimit_zero`,
  `Papers.arxiv_2412_03511.criticalInvTemp_nonneg`,
  `Papers.arxiv_2412_03511.criticalInvTemp_le_sqrt_two_log_two`,
  `Papers.arxiv_2412_03511.criticalInvTemp_purePSpin_le`,
  `Papers.arxiv_2412_03511.hasAnnealedFreeEnergyLimit_of_le`,
  `Papers.arxiv_2412_03511.hasAnnealedFreeEnergyLimit_of_lt_criticalInvTemp`:
  Gaussian integration-by-parts derivative of the free energy, monotonicity, and interval
  structure of the annealed phase $[0, \beta_c)$.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 1, lines 145–152: annealed free-energy limit definition of $\beta_c$ and pure $p$-spin
    asymptotics $\beta_c(p) = (1 - o_p(1))\sqrt{2\log 2} \le \sqrt{2\log 2}$.
  - Section 2, Equation (2.4), lines 277–282: Lipschitz constant $|\beta|\sqrt{N\xi(1)}$ of
    $\log Z_N(\beta)$ and Gaussian concentration around $\mathbb{E}\log Z_N(\beta)$.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Partition function Lipschitz continuity and Gaussian concentration -/

private lemma log_partitionFn_sub_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β : ℝ) (G₁ G₂ : DisorderSpace N P) :
    Real.log (partitionFn γ β G₁) - Real.log (partitionFn γ β G₂) ≤
      |β| * Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1) * ‖G₁ - G₂‖ := by
  set C : ℝ := |β| * Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1) * ‖G₁ - G₂‖
  have hterm (σ : Fin N → Bool) :
      Real.exp (β * hamiltonian γ G₁ σ) ≤ Real.exp C * Real.exp (β * hamiltonian γ G₂ σ) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiff : β * hamiltonian γ G₁ σ - β * hamiltonian γ G₂ σ ≤ C := by
      calc β * hamiltonian γ G₁ σ - β * hamiltonian γ G₂ σ
          = β * ⟪spinFeature (P := P) γ σ, G₁ - G₂⟫ := by
              rw [hamiltonian_eq_inner_spinFeature, hamiltonian_eq_inner_spinFeature,
                ← mul_sub, ← inner_sub_right]
        _ ≤ |β * ⟪spinFeature (P := P) γ σ, G₁ - G₂⟫| := le_abs_self _
        _ = |β| * |⟪spinFeature (P := P) γ σ, G₁ - G₂⟫| := abs_mul _ _
        _ ≤ |β| * (‖spinFeature (P := P) γ σ‖ * ‖G₁ - G₂‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ = C := by rw [norm_spinFeature hN hγ σ, ← mul_assoc]
    linarith
  have hsum : partitionFn γ β G₁ ≤ Real.exp C * partitionFn γ β G₂ := by
    rw [partitionFn_def, partitionFn_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ ↦ hterm σ
  have hlog := Real.log_le_log (partitionFn_pos γ β G₁) hsum
  rw [Real.log_mul (Real.exp_pos C).ne' (partitionFn_ne_zero γ β G₂), Real.log_exp] at hlog
  linarith

/-- For $N \ge 1$, $\mathbf{G} \mapsto \log Z_N(\beta; \mathbf{G})$ is Lipschitz on
`DisorderSpace N P` with Lipschitz constant $|\beta|\sqrt{N \xi(1)}$. -/
theorem lipschitzWith_log_partitionFn {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β : ℝ) :
    LipschitzWith ⟨|β| * Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1), by positivity⟩
      (fun G : DisorderSpace N P ↦ Real.log (partitionFn γ β G)) := by
  refine LipschitzWith.of_dist_le_mul fun G₁ G₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  change |Real.log (partitionFn γ β G₁) - Real.log (partitionFn γ β G₂)| ≤
    (|β| * Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1)) * ‖G₁ - G₂‖
  rw [abs_sub_le_iff]
  refine ⟨log_partitionFn_sub_le hN hγ β G₁ G₂, ?_⟩
  simpa [norm_sub_rev] using log_partitionFn_sub_le hN hγ β G₂ G₁

/-- Integrability of $\log Z_N(\beta; \mathbf{G})$ under standard Gaussian disorder. -/
theorem integrable_log_partitionFn (N P : ℕ) {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) (β : ℝ) :
    Integrable (fun G : DisorderSpace N P ↦ Real.log (partitionFn γ β G))
      (stdGaussian (DisorderSpace N P)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hEmpty : IsEmpty (DisorderIndex 0 P) := ⟨fun c ↦ Fin.elim0 (c.2 0)⟩
    have hzero : (fun G : DisorderSpace 0 P ↦ Real.log (partitionFn γ β G)) = 0 := by
      funext G
      have hG : G = 0 := Subsingleton.elim G 0
      rw [hG, partitionFn_def]
      simp [hamiltonian_zero_disorder]
    rw [hzero]
    exact integrable_zero _ _ _
  · exact integrable_of_lipschitzWith_stdGaussian (lipschitzWith_log_partitionFn hN hγ β)

private lemma le_one_div_mul_sub_iff {M : ℝ} (hM : 0 < M) (t a b : ℝ) :
    t ≤ (1 / M) * a - (1 / M) * b ↔ M * t ≤ a - b := by
  have hMne : M ≠ 0 := hM.ne'
  constructor <;> intro h
  · have hm := mul_le_mul_of_nonneg_left h hM.le
    field_simp [hMne] at hm ⊢
    linarith
  · have hm := div_le_div_of_nonneg_right h hM.le
    field_simp [hMne] at hm ⊢
    linarith

private lemma gaussian_tail_exp_eq {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ} (hβ : 0 < β) (t : ℝ) {K : ℝ≥0}
    (hK : (K : ℝ) = |β| * Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1)) :
    -((N : ℝ) * t) ^ 2 / (2 * (K : ℝ) ^ 2) =
      -(N : ℝ) * t ^ 2 / (2 * β ^ 2 * pSpinCovSeries γ 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hβne : β ≠ 0 := hβ.ne'
  have hξne : pSpinCovSeries γ 1 ≠ 0 := hγ.covSeries_one_pos.ne'
  have hKsq : (K : ℝ) ^ 2 = β ^ 2 * ((N : ℝ) * pSpinCovSeries γ 1) := by
    rw [hK, mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg hNpos.le hγ.covSeries_one_pos.le)]
  rw [hKsq]
  field_simp [hNne, hβne, hξne]

/-- Upper-tail Gaussian concentration of the normalized log-partition function
$\frac{1}{N}\log Z_N(\beta)$ above its expectation `freeEnergy N P γ β`. -/
theorem measureReal_log_partitionFn_sub_freeEnergy_ge_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    (stdGaussian (DisorderSpace N P)).real
      {G : DisorderSpace N P |
        t ≤ (1 / (N : ℝ)) * Real.log (partitionFn γ β G) - freeEnergy N P γ β} ≤
      Real.exp (-(N : ℝ) * t ^ 2 / (2 * β ^ 2 * pSpinCovSeries γ 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hset : {G : DisorderSpace N P |
        t ≤ (1 / (N : ℝ)) * Real.log (partitionFn γ β G) - freeEnergy N P γ β} =
      {G : DisorderSpace N P |
        (N : ℝ) * t ≤ Real.log (partitionFn γ β G) -
          ∫ y, Real.log (partitionFn γ β y) ∂stdGaussian (DisorderSpace N P)} := by
    ext G
    simp only [Set.mem_ofPred_eq, freeEnergy_def]
    exact le_one_div_mul_sub_iff hNpos t _ _
  rw [hset]
  refine (measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
    (lipschitzWith_log_partitionFn hN hγ β) (mul_nonneg hNpos.le ht)).trans_eq ?_
  exact congrArg Real.exp (gaussian_tail_exp_eq hN hγ hβ t rfl)

/-- Lower-tail Gaussian concentration of $\frac{1}{N}\log Z_N(\beta)$ below `freeEnergy N P γ β`. -/
theorem measureReal_freeEnergy_sub_log_partitionFn_ge_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    (stdGaussian (DisorderSpace N P)).real
      {G : DisorderSpace N P |
        t ≤ freeEnergy N P γ β - (1 / (N : ℝ)) * Real.log (partitionFn γ β G)} ≤
      Real.exp (-(N : ℝ) * t ^ 2 / (2 * β ^ 2 * pSpinCovSeries γ 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlip_neg : LipschitzWith
      (⟨|β| * Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1), by positivity⟩ : ℝ≥0)
      (fun G : DisorderSpace N P ↦ -Real.log (partitionFn γ β G)) := by
    refine LipschitzWith.of_dist_le_mul fun G₁ G₂ ↦ ?_
    simpa [Real.dist_eq] using (lipschitzWith_log_partitionFn hN hγ β).dist_le_mul G₁ G₂
  have hset : {G : DisorderSpace N P |
        t ≤ freeEnergy N P γ β - (1 / (N : ℝ)) * Real.log (partitionFn γ β G)} =
      {G : DisorderSpace N P |
        (N : ℝ) * t ≤ -Real.log (partitionFn γ β G) -
          ∫ y, -Real.log (partitionFn γ β y) ∂stdGaussian (DisorderSpace N P)} := by
    ext G
    simp only [Set.mem_ofPred_eq, freeEnergy_def, integral_neg]
    have key := le_one_div_mul_sub_iff hNpos t (-Real.log (partitionFn γ β G))
      (-∫ y, Real.log (partitionFn γ β y) ∂stdGaussian (DisorderSpace N P))
    constructor <;> intro h
    · exact key.mp (by linarith)
    · linarith [key.mpr h]
  rw [hset]
  refine (measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
    hlip_neg (mul_nonneg hNpos.le ht)).trans_eq ?_
  exact congrArg Real.exp (gaussian_tail_exp_eq hN hγ hβ t rfl)

/-- Two-sided Gaussian concentration of $\frac{1}{N}\log Z_N(\beta)$ around `freeEnergy N P γ β`. -/
theorem measureReal_abs_log_partitionFn_sub_freeEnergy_ge_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    (stdGaussian (DisorderSpace N P)).real
      {G : DisorderSpace N P |
        t ≤ |(1 / (N : ℝ)) * Real.log (partitionFn γ β G) - freeEnergy N P γ β|} ≤
      2 * Real.exp (-(N : ℝ) * t ^ 2 / (2 * β ^ 2 * pSpinCovSeries γ 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hset : {G : DisorderSpace N P |
        t ≤ |(1 / (N : ℝ)) * Real.log (partitionFn γ β G) - freeEnergy N P γ β|} =
      {G : DisorderSpace N P |
        (N : ℝ) * t ≤ |Real.log (partitionFn γ β G) -
          ∫ y, Real.log (partitionFn γ β y) ∂stdGaussian (DisorderSpace N P)|} := by
    ext G
    simp only [Set.mem_ofPred_eq, freeEnergy_def]
    have hpull : (1 / (N : ℝ)) * Real.log (partitionFn γ β G) -
        1 / (N : ℝ) * ∫ y, Real.log (partitionFn γ β y) ∂stdGaussian (DisorderSpace N P) =
        (1 / (N : ℝ)) * (Real.log (partitionFn γ β G) -
          ∫ y, Real.log (partitionFn γ β y) ∂stdGaussian (DisorderSpace N P)) := by ring
    rw [hpull, abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
    simpa [sub_zero] using le_one_div_mul_sub_iff hNpos t
      |Real.log (partitionFn γ β G) -
        ∫ y, Real.log (partitionFn γ β y) ∂stdGaussian (DisorderSpace N P)| 0
  rw [hset]
  refine (measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith
    (lipschitzWith_log_partitionFn hN hγ β) (mul_nonneg hNpos.le ht)).trans_eq ?_
  exact congrArg (2 * Real.exp ·) (gaussian_tail_exp_eq hN hγ hβ t rfl)

/-! ### Section 2: Annealed expectation and free-energy upper bounds -/

private lemma hasLaw_inner_stdGaussian {N P : ℕ} (v : DisorderSpace N P) :
    HasLaw (fun G : DisorderSpace N P ↦ ⟪v, G⟫)
      (gaussianReal 0 (NNReal.mk (‖v‖ ^ 2) (sq_nonneg ‖v‖)))
      (stdGaussian (DisorderSpace N P)) := by
  let L : StrongDual ℝ (DisorderSpace N P) := innerSL ℝ v
  refine ⟨L.measurable.aemeasurable, ?_⟩
  change (stdGaussian (DisorderSpace N P)).map L = _
  rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  congr 1
  ext
  simp [L, innerSL_apply_norm]

private lemma integrable_exp_mul_inner_stdGaussian {N P : ℕ} (v : DisorderSpace N P) (t : ℝ) :
    Integrable (fun G : DisorderSpace N P ↦ Real.exp (t * ⟪v, G⟫))
      (stdGaussian (DisorderSpace N P)) := by
  have hlaw := hasLaw_inner_stdGaussian v
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x))
      (gaussianReal 0 (NNReal.mk (‖v‖ ^ 2) (sq_nonneg ‖v‖))) :=
    integrable_exp_mul_gaussianReal t
  exact hlaw.integrable_comp hint

private lemma integral_exp_mul_inner_stdGaussian {N P : ℕ} (v : DisorderSpace N P) (t : ℝ) :
    ∫ G : DisorderSpace N P, Real.exp (t * ⟪v, G⟫) ∂stdGaussian (DisorderSpace N P) =
      Real.exp (‖v‖ ^ 2 * t ^ 2 / 2) := by
  have hmgf := mgf_gaussianReal (hasLaw_inner_stdGaussian v) t
  simpa [mgf] using hmgf

/-- Moment generating function $\mathbb{E}[e^{t H_N(\sigma)}] = e^{t^2 N \xi(1) / 2}$ of the
mixed $p$-spin Hamiltonian at a fixed configuration $\sigma$. -/
theorem integral_exp_mul_hamiltonian {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (t : ℝ) (σ : Fin N → Bool) :
    ∫ G : DisorderSpace N P, Real.exp (t * hamiltonian γ G σ) ∂stdGaussian (DisorderSpace N P) =
      Real.exp (t ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2) := by
  simp_rw [hamiltonian_eq_inner_spinFeature]
  rw [integral_exp_mul_inner_stdGaussian, norm_spinFeature_sq hN hγ σ]
  ring_nf

/-- Annealed partition function expectation $\mathbb{E}[Z_N(\beta)] = 2^N e^{\beta^2 N \xi(1)/2}$.
-/
theorem integral_partitionFn {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β : ℝ) :
    ∫ G : DisorderSpace N P, partitionFn γ β G ∂stdGaussian (DisorderSpace N P) =
      (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2) := by
  simp_rw [partitionFn_def]
  rw [integral_finsetSum _ fun σ _ ↦ ?_]
  · simp_rw [integral_exp_mul_hamiltonian hN hγ β]
    simp [Finset.sum_const, Fintype.card_bool]
  · simp_rw [hamiltonian_eq_inner_spinFeature]
    exact integrable_exp_mul_inner_stdGaussian _ _

/-- Annealed Jensen upper bound $\frac{1}{N}\mathbb{E}\log Z_N(\beta) \le
\frac{\beta^2 \xi(1)}{2} + \log 2$. -/
theorem freeEnergy_le_annealed {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β : ℝ) :
    freeEnergy N P γ β ≤ β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set EZ : ℝ := (2 : ℝ) ^ N * Real.exp (β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2)
  have hEZ_pos : 0 < EZ := mul_pos (pow_pos zero_lt_two N) (Real.exp_pos _)
  have hpt (G : DisorderSpace N P) :
      Real.log (partitionFn γ β G) - Real.log EZ ≤ partitionFn γ β G / EZ - 1 := by
    have hdiv : 0 < partitionFn γ β G / EZ := div_pos (partitionFn_pos γ β G) hEZ_pos
    simpa [Real.log_div (partitionFn_ne_zero γ β G) hEZ_pos.ne'] using
      Real.log_le_sub_one_of_pos hdiv
  have hint_Z : Integrable (fun G : DisorderSpace N P ↦ partitionFn γ β G)
      (stdGaussian (DisorderSpace N P)) := by
    simp_rw [partitionFn_def, hamiltonian_eq_inner_spinFeature]
    exact integrable_finsetSum _ fun σ _ ↦ integrable_exp_mul_inner_stdGaussian _ _
  have hint_lhs : Integrable
      (fun G : DisorderSpace N P ↦ Real.log (partitionFn γ β G) - Real.log EZ)
      (stdGaussian (DisorderSpace N P)) :=
    (integrable_log_partitionFn N P hγ β).sub (integrable_const _)
  have hint_rhs : Integrable (fun G : DisorderSpace N P ↦ partitionFn γ β G / EZ - 1)
      (stdGaussian (DisorderSpace N P)) :=
    (hint_Z.div_const EZ).sub (integrable_const _)
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_sub (integrable_log_partitionFn N P hγ β) (integrable_const _),
    integral_sub (hint_Z.div_const EZ) (integrable_const _), integral_div,
    integral_partitionFn hN hγ β, div_self hEZ_pos.ne', integral_const, integral_const] at hint_le
  simp only [probReal_univ, one_smul, sub_self] at hint_le
  have hlogEZ : Real.log EZ =
      (N : ℝ) * Real.log 2 + β ^ 2 * (N : ℝ) * pSpinCovSeries γ 1 / 2 := by
    rw [Real.log_mul (pow_pos zero_lt_two N).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  rw [freeEnergy_def]
  have hle : ∫ G : DisorderSpace N P, Real.log (partitionFn γ β G)
      ∂stdGaussian (DisorderSpace N P) ≤ Real.log EZ := by linarith
  have hmul := mul_le_mul_of_nonneg_left (hle.trans_eq hlogEZ) (one_div_nonneg.mpr hNpos.le)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  refine hmul.trans_eq ?_
  field_simp [hNne]
  ring

private lemma rpow_sum_le_sum_rpow {ι : Type*} {F : Finset ι} (hF : F.Nonempty) {a : ι → ℝ}
    (ha : ∀ i ∈ F, 0 < a i) {s : ℝ} (hs1 : s ≤ 1) :
    (∑ i ∈ F, a i) ^ s ≤ ∑ i ∈ F, a i ^ s := by
  set S : ℝ := ∑ i ∈ F, a i
  have hS : 0 < S := Finset.sum_pos ha hF
  have hsum : 1 ≤ (∑ i ∈ F, a i ^ s) / S ^ s := by
    have h1 : 1 = ∑ i ∈ F, a i / S := by rw [← Finset.sum_div, div_self hS.ne']
    rw [h1, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hle1 : a i / S ≤ 1 :=
      div_le_one_of_le₀ (Finset.single_le_sum (fun j hj ↦ (ha j hj).le) hi) hS.le
    have hrpow := Real.rpow_le_rpow_of_exponent_ge (div_pos (ha i hi) hS) hle1 hs1
    simpa [Real.rpow_one, Real.div_rpow (ha i hi).le hS.le] using hrpow
  simpa only [one_mul] using (le_div_iff₀ (Real.rpow_pos_of_pos hS s)).mp hsum

/-- Fractional-moment free-energy bound $\frac{1}{N}\mathbb{E}\log Z_N(\beta) \le
\beta \sqrt{2 \xi(1) \log 2}$ for $\beta > \sqrt{2 \log 2 / \xi(1)}$. -/
theorem freeEnergy_le_sqrt_two_log_two {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ}
    (hβ : Real.sqrt (2 * Real.log 2 / pSpinCovSeries γ 1) < β) :
    freeEnergy N P γ β ≤ β * Real.sqrt (2 * pSpinCovSeries γ 1 * Real.log 2) := by
  have hξ_pos : 0 < pSpinCovSeries γ 1 := hγ.covSeries_one_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set β₀ : ℝ := Real.sqrt (2 * Real.log 2 / pSpinCovSeries γ 1)
  have hβ₀_pos : 0 < β₀ := Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two hlog2_pos) hξ_pos)
  have hβ_pos : 0 < β := hβ₀_pos.trans hβ
  set s : ℝ := β₀ / β
  have hs0 : 0 < s := div_pos hβ₀_pos hβ_pos
  have hs1 : s ≤ 1 := (div_le_one hβ_pos).mpr hβ.le
  have hpt (G : DisorderSpace N P) :
      s * Real.log (partitionFn γ β G) ≤ Real.log (partitionFn γ (s * β) G) := by
    rw [← Real.log_rpow (partitionFn_pos γ β G) s]
    refine Real.log_le_log (Real.rpow_pos_of_pos (partitionFn_pos γ β G) s) ?_
    rw [partitionFn_def, partitionFn_def]
    refine (rpow_sum_le_sum_rpow Finset.univ_nonempty (fun _ _ ↦ Real.exp_pos _) hs1).trans_eq ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Real.exp_mul, mul_comm (β * _), mul_assoc]
  have hint_le := integral_mono
    ((integrable_log_partitionFn N P hγ β).const_mul s)
    (integrable_log_partitionFn N P hγ (s * β)) hpt
  rw [integral_const_mul] at hint_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfe_le : s * freeEnergy N P γ β ≤ freeEnergy N P γ (s * β) := by
    rw [freeEnergy_def, freeEnergy_def]
    calc s * (1 / (N : ℝ) * ∫ G, Real.log (partitionFn γ β G) ∂stdGaussian (DisorderSpace N P))
        = (1 / (N : ℝ)) * (s * ∫ G, Real.log (partitionFn γ β G)
            ∂stdGaussian (DisorderSpace N P)) := by ring
      _ ≤ (1 / (N : ℝ)) * ∫ G, Real.log (partitionFn γ (s * β) G)
            ∂stdGaussian (DisorderSpace N P) :=
          mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr hNpos.le)
  have hsβ : s * β = β₀ := div_mul_cancel₀ β₀ hβ_pos.ne'
  have hann := freeEnergy_le_annealed hN hγ (s * β)
  rw [hsβ] at hfe_le hann
  have hβ₀_sq : β₀ ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 = 2 * Real.log 2 := by
    have hsq : β₀ ^ 2 = 2 * Real.log 2 / pSpinCovSeries γ 1 :=
      Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog2_pos.le) hξ_pos.le)
    rw [hsq, div_mul_cancel₀ _ hξ_pos.ne']
    ring
  have hs_fe : freeEnergy N P γ β * s ≤ 2 * Real.log 2 := by
    rw [mul_comm]
    exact (hfe_le.trans hann).trans_eq hβ₀_sq
  have hdiv : freeEnergy N P γ β ≤ (2 * Real.log 2) / s := (le_div_iff₀ hs0).mpr hs_fe
  refine hdiv.trans_eq ?_
  have hrew : (2 * Real.log 2) / (β₀ / β) = β * (2 * Real.log 2 / β₀) := by field_simp
  rw [hrew]
  congr 1
  have hprod : Real.sqrt (2 * pSpinCovSeries γ 1 * Real.log 2) * β₀ = 2 * Real.log 2 := by
    rw [mul_comm, ← Real.sqrt_mul (div_nonneg (mul_nonneg zero_le_two hlog2_pos.le) hξ_pos.le)]
    have harg : 2 * Real.log 2 / pSpinCovSeries γ 1 *
        (2 * pSpinCovSeries γ 1 * Real.log 2) = (2 * Real.log 2) ^ 2 := by
      field_simp [hξ_pos.ne']
    rw [harg, Real.sqrt_sq (mul_nonneg zero_le_two hlog2_pos.le)]
  exact (div_eq_iff hβ₀_pos.ne').mpr hprod.symm

/-! ### Section 3: Free-energy derivative, monotonicity, and annealed phase $[0, \beta_c)$ -/

private lemma gibbsSingleton_nonneg {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (G : DisorderSpace N P)
    (σ : Fin N → Bool) :
    0 ≤ (gibbsMeasure γ β G).real {σ} := by
  rw [gibbsMeasure_real_singleton]
  exact div_nonneg (Real.exp_pos _).le (partitionFn_pos γ β G).le

private lemma gibbsSingleton_le_one {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (G : DisorderSpace N P)
    (σ : Fin N → Bool) :
    (gibbsMeasure γ β G).real {σ} ≤ 1 := by
  rw [gibbsMeasure_real_singleton]
  refine div_le_one_of_le₀ ?_ (partitionFn_pos γ β G).le
  rw [partitionFn_def]
  exact Finset.single_le_sum (f := fun τ ↦ Real.exp (β * hamiltonian γ G τ))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ)

private lemma sum_gibbsSingleton {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (G : DisorderSpace N P) :
    ∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} = 1 := by
  simp_rw [gibbsMeasure_real_singleton, ← Finset.sum_div, ← partitionFn_def,
    div_self (partitionFn_ne_zero γ β G)]

private lemma contDiff_gibbsSingleton {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (σ : Fin N → Bool) :
    ContDiff ℝ 1 (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real {σ}) := by
  have hexp (τ : Fin N → Bool) :
      ContDiff ℝ 1 (fun G : DisorderSpace N P ↦ Real.exp (β * hamiltonian γ G τ)) := by
    simp_rw [hamiltonian_eq_inner_spinFeature]
    exact Real.contDiff_exp.comp
      (contDiff_const.mul (innerSL ℝ (spinFeature (P := P) γ τ)).contDiff)
  have hZ : ContDiff ℝ 1 (fun G : DisorderSpace N P ↦ partitionFn γ β G) := by
    have heq : (fun G : DisorderSpace N P ↦ partitionFn γ β G) =
        fun G ↦ ∑ τ : Fin N → Bool, Real.exp (β * hamiltonian γ G τ) :=
      funext (partitionFn_def γ β)
    rw [heq]
    exact ContDiff.sum fun τ _ ↦ hexp τ
  have heq : (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real {σ}) =
      (fun G ↦ Real.exp (β * hamiltonian γ G σ)) / (fun G ↦ partitionFn γ β G) := by
    funext G
    simp [gibbsMeasure_real_singleton]
  rw [heq]
  exact (hexp σ).div hZ (partitionFn_ne_zero γ β)

private lemma hasFDerivAt_gibbsSingleton {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (G : DisorderSpace N P) (σ : Fin N → Bool) :
    HasFDerivAt (fun G' : DisorderSpace N P ↦ (gibbsMeasure γ β G').real {σ})
      ((β * (gibbsMeasure γ β G).real {σ}) •
        (innerSL ℝ (spinFeature (P := P) γ σ) -
          ∑ τ : Fin N → Bool,
            (gibbsMeasure γ β G).real {τ} • innerSL ℝ (spinFeature (P := P) γ τ)))
      G := by
  have hexp (τ : Fin N → Bool) :
      HasFDerivAt (fun G' : DisorderSpace N P ↦ Real.exp (β * hamiltonian γ G' τ))
        ((Real.exp (β * hamiltonian γ G τ) * β) • innerSL ℝ (spinFeature (P := P) γ τ)) G := by
    have hlin : HasFDerivAt (fun G' : DisorderSpace N P ↦ β * hamiltonian γ G' τ)
        (β • innerSL ℝ (spinFeature (P := P) γ τ)) G := by
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact (β • innerSL ℝ (spinFeature (P := P) γ τ)).hasFDerivAt
    simpa [smul_smul, hamiltonian_eq_inner_spinFeature] using hlin.exp
  have hZ : HasFDerivAt (fun G' : DisorderSpace N P ↦ partitionFn γ β G')
      (∑ τ : Fin N → Bool,
        (Real.exp (β * hamiltonian γ G τ) * β) • innerSL ℝ (spinFeature (P := P) γ τ)) G := by
    have heq : (fun G' : DisorderSpace N P ↦ partitionFn γ β G') =
        fun G' ↦ ∑ τ : Fin N → Bool, Real.exp (β * hamiltonian γ G' τ) :=
      funext (partitionFn_def γ β)
    rw [heq]
    exact HasFDerivAt.fun_sum fun τ _ ↦ hexp τ
  have hinv : HasFDerivAt (fun G' : DisorderSpace N P ↦ (partitionFn γ β G')⁻¹)
      ((-(partitionFn γ β G ^ 2)⁻¹) •
        ∑ τ : Fin N → Bool,
          (Real.exp (β * hamiltonian γ G τ) * β) • innerSL ℝ (spinFeature (P := P) γ τ)) G :=
    (hasDerivAt_inv (partitionFn_ne_zero γ β G)).comp_hasFDerivAt G hZ
  have hprod := (hexp σ).mul hinv
  have heq_fn : (fun G' : DisorderSpace N P ↦ (gibbsMeasure γ β G').real {σ}) =
      ((fun G' ↦ Real.exp (β * hamiltonian γ G' σ)) *
        (fun G' ↦ (partitionFn γ β G')⁻¹)) := by
    funext G'
    simp [gibbsMeasure_real_singleton, div_eq_mul_inv]
  rw [heq_fn]
  refine hprod.congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, sub_apply, sum_apply, innerSL_apply_apply,
    gibbsMeasure_real_singleton, smul_eq_mul]
  have hZne : partitionFn γ β G ≠ 0 := partitionFn_ne_zero γ β G
  set Z : ℝ := partitionFn γ β G
  set w : (Fin N → Bool) → ℝ := fun τ ↦ Real.exp (β * hamiltonian γ G τ)
  have hsum_pull : -(Z ^ 2)⁻¹ * ∑ τ : Fin N → Bool, w τ * β * ⟪spinFeature (P := P) γ τ, h⟫ =
      -(Z⁻¹ * ∑ τ : Fin N → Bool, w τ / Z * ⟪spinFeature (P := P) γ τ, h⟫ * β) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    field_simp [hZne]
  change w σ * (-(Z ^ 2)⁻¹ * ∑ τ : Fin N → Bool, w τ * β * ⟪spinFeature (P := P) γ τ, h⟫) +
      Z⁻¹ * (w σ * β * ⟪spinFeature (P := P) γ σ, h⟫) =
    β * (w σ / Z) * (⟪spinFeature (P := P) γ σ, h⟫ -
      ∑ τ : Fin N → Bool, w τ / Z * ⟪spinFeature (P := P) γ τ, h⟫)
  rw [hsum_pull]
  field_simp [hZne]
  have hsum_beta :
      (∑ x : Fin N → Bool, w x * ⟪spinFeature (P := P) γ x, h⟫ * β / Z) =
        β * ∑ x : Fin N → Bool, w x * ⟪spinFeature (P := P) γ x, h⟫ / Z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hsum_beta]
  ring

private lemma norm_fderiv_gibbsSingleton_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β : ℝ) (G : DisorderSpace N P) (σ : Fin N → Bool) :
    ‖fderiv ℝ (fun G' : DisorderSpace N P ↦ (gibbsMeasure γ β G').real {σ}) G‖ ≤
      2 * |β| * Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1) := by
  rw [(hasFDerivAt_gibbsSingleton γ β G σ).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  simp only [smul_apply, sub_apply, sum_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
  set C : ℝ := Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1)
  have hterm1 : |⟪spinFeature (P := P) γ σ, h⟫| ≤ C * ‖h‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_spinFeature hN hγ σ])
  have hterm2 : |∑ τ : Fin N → Bool,
      (gibbsMeasure γ β G).real {τ} * ⟪spinFeature (P := P) γ τ, h⟫| ≤ C * ‖h‖ := by
    calc |∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} * ⟪spinFeature (P := P) γ τ, h⟫|
        ≤ ∑ τ : Fin N → Bool,
            |(gibbsMeasure γ β G).real {τ} * ⟪spinFeature (P := P) γ τ, h⟫| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} * (C * ‖h‖) := by
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (gibbsSingleton_nonneg γ β G τ)]
          refine mul_le_mul_of_nonneg_left ?_ (gibbsSingleton_nonneg γ β G τ)
          exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_spinFeature hN hγ τ])
      _ = C * ‖h‖ := by rw [← Finset.sum_mul, sum_gibbsSingleton, one_mul]
  have hsub : |⟪spinFeature (P := P) γ σ, h⟫ -
      ∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} * ⟪spinFeature (P := P) γ τ, h⟫| ≤
      2 * C * ‖h‖ :=
    (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  rw [abs_mul, abs_mul, abs_of_nonneg (gibbsSingleton_nonneg γ β G σ)]
  calc |β| * (gibbsMeasure γ β G).real {σ} *
        |⟪spinFeature (P := P) γ σ, h⟫ -
          ∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} * ⟪spinFeature (P := P) γ τ, h⟫|
      ≤ |β| * 1 * (2 * C * ‖h‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (gibbsSingleton_le_one γ β G σ) (abs_nonneg _))
          hsub (abs_nonneg _) (by positivity)
    _ = 2 * |β| * C * ‖h‖ := by ring

private lemma euclidean_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) :
    ∑ c : ι, v c • EuclideanSpace.single c (1 : ℝ) = v := by
  ext i
  simp [WithLp.ofLp_sum, EuclideanSpace.single, Pi.single_apply]

private lemma integral_hamiltonian_mul_gibbsSingleton {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β : ℝ) (σ : Fin N → Bool) :
    ∫ G : DisorderSpace N P,
        hamiltonian γ G σ * (gibbsMeasure γ β G).real {σ} ∂stdGaussian (DisorderSpace N P) =
      ∫ G : DisorderSpace N P,
        β * (gibbsMeasure γ β G).real {σ} *
          ((N : ℝ) * pSpinCovSeries γ 1 -
            ⟪∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} • spinFeature (P := P) γ τ,
              spinFeature (P := P) γ σ⟫)
        ∂stdGaussian (DisorderSpace N P) := by
  classical
  set u : DisorderSpace N P → ℝ := fun G ↦ (gibbsMeasure γ β G).real {σ}
  have hu_c1 : ContDiff ℝ 1 u := contDiff_gibbsSingleton γ β σ
  have hu_bdd (G : DisorderSpace N P) : |u G| ≤ 1 := by
    rw [abs_of_nonneg (gibbsSingleton_nonneg γ β G σ)]
    exact gibbsSingleton_le_one γ β G σ
  have hdu_bdd (G : DisorderSpace N P) :
      ‖fderiv ℝ u G‖ ≤ 2 * |β| * Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1) :=
    norm_fderiv_gibbsSingleton_le hN hγ β G σ
  have hint_norm : Integrable (fun G : DisorderSpace N P ↦ ‖G‖)
      (stdGaussian (DisorderSpace N P)) :=
    (integrable_of_lipschitzWith_stdGaussian
      (LipschitzWith.id (α := DisorderSpace N P))).norm
  have hint_coord (c : DisorderIndex N P) :
      Integrable (fun G : DisorderSpace N P ↦ spinFeature (P := P) γ σ c * (G c * u G))
        (stdGaussian (DisorderSpace N P)) := by
    have hcont : Continuous (fun G : DisorderSpace N P ↦
        spinFeature (P := P) γ σ c * (G c * u G)) :=
      continuous_const.mul ((PiLp.continuous_apply 2 _ c).mul hu_c1.continuous)
    refine (hint_norm.const_mul |spinFeature (P := P) γ σ c|).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun G ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hGc : |G c| ≤ ‖G‖ := PiLp.norm_apply_le G c
    calc |spinFeature (P := P) γ σ c| * (|G c| * |u G|)
        ≤ |spinFeature (P := P) γ σ c| * (‖G‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hGc (hu_bdd G) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      _ = |spinFeature (P := P) γ σ c| * ‖G‖ := by ring
  have hint_part (c : DisorderIndex N P) :
      Integrable (fun G : DisorderSpace N P ↦
        spinFeature (P := P) γ σ c * fderiv ℝ u G (EuclideanSpace.single c 1))
        (stdGaussian (DisorderSpace N P)) := by
    set B : ℝ := 2 * |β| * Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1)
    have hcont : Continuous (fun G : DisorderSpace N P ↦
        spinFeature (P := P) γ σ c * fderiv ℝ u G (EuclideanSpace.single c 1)) :=
      continuous_const.mul ((hu_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    refine (integrable_const (|spinFeature (P := P) γ σ c| * B)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun G ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |fderiv ℝ u G (EuclideanSpace.single c 1)|
        ≤ ‖fderiv ℝ u G‖ * ‖(EuclideanSpace.single c 1 : DisorderSpace N P)‖ := by
          simpa only [Real.norm_eq_abs] using
            ContinuousLinearMap.le_opNorm (fderiv ℝ u G) (EuclideanSpace.single c 1)
      _ ≤ B * 1 := by
          have h1 : ‖(EuclideanSpace.single c 1 : DisorderSpace N P)‖ = 1 := by
            simp [EuclideanSpace.single, PiLp.norm_single]
          rw [h1]
          exact mul_le_mul_of_nonneg_right (hdu_bdd G) zero_le_one
      _ = B := mul_one B
  have h_lhs : (fun G : DisorderSpace N P ↦ hamiltonian γ G σ * u G) =
      fun G ↦ ∑ c : DisorderIndex N P, spinFeature (P := P) γ σ c * (G c * u G) := by
    funext G
    rw [hamiltonian_eq_inner_spinFeature, PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [h_lhs, integral_finsetSum _ fun c _ ↦ hint_coord c]
  have hstep (c : DisorderIndex N P) :
      ∫ G : DisorderSpace N P, spinFeature (P := P) γ σ c * (G c * u G)
          ∂stdGaussian (DisorderSpace N P) =
        ∫ G : DisorderSpace N P,
          spinFeature (P := P) γ σ c * fderiv ℝ u G (EuclideanSpace.single c 1)
          ∂stdGaussian (DisorderSpace N P) := by
    rw [integral_const_mul, integral_const_mul,
      integral_coord_mul_eq_integral_partial_stdGaussian hu_c1 hu_bdd hdu_bdd c]
  simp_rw [hstep, ← integral_finsetSum _ fun c _ ↦ hint_part c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
  dsimp only
  have hlin : ∑ c : DisorderIndex N P,
        spinFeature (P := P) γ σ c * fderiv ℝ u G (EuclideanSpace.single c 1) =
      fderiv ℝ u G (spinFeature (P := P) γ σ) := by
    have hsum := map_sum (fderiv ℝ u G)
      (fun c : DisorderIndex N P ↦
        spinFeature (P := P) γ σ c • EuclideanSpace.single c (1 : ℝ)) Finset.univ
    rw [euclidean_eq_sum_single] at hsum
    simpa [map_smul, smul_eq_mul] using hsum.symm
  rw [hlin, (hasFDerivAt_gibbsSingleton γ β G σ).fderiv]
  simp only [smul_apply, sub_apply, sum_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_self_eq_norm_sq, norm_spinFeature_sq hN hγ σ, sum_inner]
  have hsum_eq : ∑ τ : Fin N → Bool,
        (gibbsMeasure γ β G).real {τ} *
          ⟪spinFeature (P := P) γ τ, spinFeature (P := P) γ σ⟫ =
      ∑ τ : Fin N → Bool,
        ⟪(gibbsMeasure γ β G).real {τ} • spinFeature (P := P) γ τ,
          spinFeature (P := P) γ σ⟫ :=
    Finset.sum_congr rfl fun τ _ ↦ (real_inner_smul_left _ _ _).symm
  rw [hsum_eq]

private lemma norm_gibbsMeanFeature_sq_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β : ℝ) (G : DisorderSpace N P) :
    ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2 ≤
      (N : ℝ) * pSpinCovSeries γ 1 := by
  have hnorm : ‖∑ σ : Fin N → Bool,
      (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ≤
      Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1) := by
    calc ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖
        ≤ ∑ σ : Fin N → Bool, ‖(gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ :=
          norm_sum_le _ _
      _ = ∑ σ : Fin N → Bool,
            (gibbsMeasure γ β G).real {σ} * Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (gibbsSingleton_nonneg γ β G σ),
            norm_spinFeature hN hγ σ]
      _ = Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1) := by
          rw [← Finset.sum_mul, sum_gibbsSingleton, one_mul]
  calc ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2
      ≤ (Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (N : ℝ) * pSpinCovSeries γ 1 :=
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) hγ.covSeries_one_pos.le)

private lemma integrable_norm_gibbsMeanFeature_sq {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (β : ℝ) :
    Integrable (fun G : DisorderSpace N P ↦
        ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2)
      (stdGaussian (DisorderSpace N P)) := by
  have hcont : Continuous (fun G : DisorderSpace N P ↦
      ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2) := by
    refine Continuous.pow (Continuous.norm (continuous_finsetSum _ fun σ _ ↦ ?_)) 2
    exact (contDiff_gibbsSingleton γ β σ).continuous.smul continuous_const
  refine (integrable_const ((N : ℝ) * pSpinCovSeries γ 1)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun G ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_gibbsMeanFeature_sq_le hN hγ β G

/-- Exact inverse-temperature derivative of `freeEnergy N P γ` obtained via parametric
differentiation and Gaussian integration by parts. -/
theorem hasDerivAt_freeEnergy {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    (β : ℝ) :
    HasDerivAt (freeEnergy N P γ)
      (β * pSpinCovSeries γ 1 -
        (β / (N : ℝ)) *
          ∫ G : DisorderSpace N P,
            ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2
            ∂stdGaussian (DisorderSpace N P))
      β := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let F : ℝ → DisorderSpace N P → ℝ := fun b G ↦ Real.log (partitionFn γ b G)
  let F' : ℝ → DisorderSpace N P → ℝ :=
    fun b G ↦ ∑ σ : Fin N → Bool, hamiltonian γ G σ * (gibbsMeasure γ b G).real {σ}
  let bound : DisorderSpace N P → ℝ :=
    fun G ↦ Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1) * ‖G‖
  have hF'_cont (b : ℝ) : Continuous (F' b) := by
    refine continuous_finsetSum _ fun σ _ ↦ ?_
    have hH : Continuous (fun G : DisorderSpace N P ↦ hamiltonian γ G σ) := by
      simp_rw [hamiltonian_eq_inner_spinFeature]
      exact (innerSL ℝ (spinFeature (P := P) γ σ)).continuous
    exact hH.mul (contDiff_gibbsSingleton γ b σ).continuous
  have hdom : ∀ G : DisorderSpace N P, ∀ b ∈ (univ : Set ℝ), ‖F' b G‖ ≤ bound G := by
    intro G b _
    rw [Real.norm_eq_abs]
    calc |∑ σ : Fin N → Bool, hamiltonian γ G σ * (gibbsMeasure γ b G).real {σ}|
        ≤ ∑ σ : Fin N → Bool, |hamiltonian γ G σ * (gibbsMeasure γ b G).real {σ}| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ : Fin N → Bool, bound G * (gibbsMeasure γ b G).real {σ} := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (gibbsSingleton_nonneg γ b G σ)]
          refine mul_le_mul_of_nonneg_right ?_ (gibbsSingleton_nonneg γ b G σ)
          rw [hamiltonian_eq_inner_spinFeature]
          exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_spinFeature hN hγ σ])
      _ = bound G := by rw [← Finset.mul_sum, sum_gibbsSingleton, mul_one]
  have hbound_int : Integrable bound (stdGaussian (DisorderSpace N P)) :=
    ((integrable_of_lipschitzWith_stdGaussian
      (LipschitzWith.id (α := DisorderSpace N P))).norm).const_mul _
  have hpt_deriv (G : DisorderSpace N P) (b : ℝ) (_ : b ∈ (univ : Set ℝ)) :
      HasDerivAt (fun x ↦ F x G) (F' b G) b := by
    have hZ : HasDerivAt (fun x ↦ partitionFn γ x G)
        (∑ σ : Fin N → Bool, hamiltonian γ G σ * Real.exp (b * hamiltonian γ G σ)) b := by
      have heq : (fun x ↦ partitionFn γ x G) =
          fun x ↦ ∑ σ : Fin N → Bool, Real.exp (x * hamiltonian γ G σ) :=
        funext fun x ↦ partitionFn_def γ x G
      rw [heq]
      refine HasDerivAt.fun_sum fun σ _ ↦ ?_
      have hlin : HasDerivAt (fun x : ℝ ↦ x * hamiltonian γ G σ) (hamiltonian γ G σ) b := by
        simpa using (hasDerivAt_id b).mul_const (hamiltonian γ G σ)
      exact (hlin.exp).congr_deriv (mul_comm _ _)
    refine (hZ.log (partitionFn_ne_zero γ b G)).congr_deriv ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [gibbsMeasure_real_singleton, mul_div_assoc]
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) univ_mem
    (Filter.Eventually.of_forall fun b ↦
      (integrable_log_partitionFn N P hγ b).aestronglyMeasurable)
    (integrable_log_partitionFn N P hγ β)
    (hF'_cont β).aestronglyMeasurable
    (Filter.Eventually.of_forall hdom)
    hbound_int
    (Filter.Eventually.of_forall hpt_deriv)).2
  have hterm_int (σ : Fin N → Bool) :
      Integrable (fun G : DisorderSpace N P ↦
        hamiltonian γ G σ * (gibbsMeasure γ β G).real {σ})
        (stdGaussian (DisorderSpace N P)) := by
    have hcont : Continuous (fun G : DisorderSpace N P ↦
        hamiltonian γ G σ * (gibbsMeasure γ β G).real {σ}) := by
      have hH : Continuous (fun G : DisorderSpace N P ↦ hamiltonian γ G σ) := by
        simp_rw [hamiltonian_eq_inner_spinFeature]
        exact (innerSL ℝ (spinFeature (P := P) γ σ)).continuous
      exact hH.mul (contDiff_gibbsSingleton γ β σ).continuous
    refine hbound_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun G ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gibbsSingleton_nonneg γ β G σ)]
    calc |hamiltonian γ G σ| * (gibbsMeasure γ β G).real {σ}
        ≤ bound G * 1 := by
          refine mul_le_mul ?_ (gibbsSingleton_le_one γ β G σ)
            (gibbsSingleton_nonneg γ β G σ) (by positivity)
          rw [hamiltonian_eq_inner_spinFeature]
          exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_spinFeature hN hγ σ])
      _ = bound G := mul_one _
  have hrhs_int (σ : Fin N → Bool) :
      Integrable (fun G : DisorderSpace N P ↦
        β * (gibbsMeasure γ β G).real {σ} *
          ((N : ℝ) * pSpinCovSeries γ 1 -
            ⟪∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} • spinFeature (P := P) γ τ,
              spinFeature (P := P) γ σ⟫))
        (stdGaussian (DisorderSpace N P)) := by
    have hcont : Continuous (fun G : DisorderSpace N P ↦
        β * (gibbsMeasure γ β G).real {σ} *
          ((N : ℝ) * pSpinCovSeries γ 1 -
            ⟪∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} • spinFeature (P := P) γ τ,
              spinFeature (P := P) γ σ⟫)) := by
      refine (continuous_const.mul (contDiff_gibbsSingleton γ β σ).continuous).mul ?_
      refine continuous_const.sub (Continuous.inner ?_ continuous_const)
      exact continuous_finsetSum _ fun τ _ ↦
        (contDiff_gibbsSingleton γ β τ).continuous.smul continuous_const
    refine (integrable_const (2 * |β| * ((N : ℝ) * pSpinCovSeries γ 1))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun G ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gibbsSingleton_nonneg γ β G σ)]
    have hinner_le :
        |⟪∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} • spinFeature (P := P) γ τ,
          spinFeature (P := P) γ σ⟫| ≤ (N : ℝ) * pSpinCovSeries γ 1 := by
      calc |⟪∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} • spinFeature (P := P) γ τ,
            spinFeature (P := P) γ σ⟫|
          ≤ ‖∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} • spinFeature (P := P) γ τ‖ *
              ‖spinFeature (P := P) γ σ‖ := abs_real_inner_le_norm _ _
        _ ≤ Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1) *
              Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1) := by
            rw [norm_spinFeature hN hγ σ]
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            rw [← Real.sqrt_sq (norm_nonneg _)]
            exact Real.sqrt_le_sqrt (norm_gibbsMeanFeature_sq_le hN hγ β G)
        _ = (N : ℝ) * pSpinCovSeries γ 1 :=
            Real.mul_self_sqrt (mul_nonneg hNpos.le hγ.covSeries_one_pos.le)
    have hsub_le :
        |(N : ℝ) * pSpinCovSeries γ 1 -
          ⟪∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} • spinFeature (P := P) γ τ,
            spinFeature (P := P) γ σ⟫| ≤ 2 * ((N : ℝ) * pSpinCovSeries γ 1) := by
      have hnn : 0 ≤ (N : ℝ) * pSpinCovSeries γ 1 := mul_nonneg hNpos.le hγ.covSeries_one_pos.le
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hnn]; linarith)
    calc |β| * (gibbsMeasure γ β G).real {σ} *
          |(N : ℝ) * pSpinCovSeries γ 1 -
            ⟪∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} • spinFeature (P := P) γ τ,
              spinFeature (P := P) γ σ⟫|
        ≤ |β| * 1 * (2 * ((N : ℝ) * pSpinCovSeries γ 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (gibbsSingleton_le_one γ β G σ) (abs_nonneg _))
            hsub_le (abs_nonneg _) (by positivity)
      _ = 2 * |β| * ((N : ℝ) * pSpinCovSeries γ 1) := by ring
  have hval : ∫ G : DisorderSpace N P, F' β G ∂stdGaussian (DisorderSpace N P) =
      β * ((N : ℝ) * pSpinCovSeries γ 1) -
        β * ∫ G : DisorderSpace N P,
          ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2
          ∂stdGaussian (DisorderSpace N P) := by
    change ∫ G : DisorderSpace N P,
        (∑ σ : Fin N → Bool, hamiltonian γ G σ * (gibbsMeasure γ β G).real {σ})
        ∂stdGaussian (DisorderSpace N P) = _
    rw [integral_finsetSum _ fun σ _ ↦ hterm_int σ]
    simp_rw [integral_hamiltonian_mul_gibbsSingleton hN hγ β]
    rw [← integral_finsetSum _ fun σ _ ↦ hrhs_int σ]
    have hpt (G : DisorderSpace N P) :
        (∑ σ : Fin N → Bool,
          β * (gibbsMeasure γ β G).real {σ} *
            ((N : ℝ) * pSpinCovSeries γ 1 -
              ⟪∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} • spinFeature (P := P) γ τ,
                spinFeature (P := P) γ σ⟫)) =
          β * ((N : ℝ) * pSpinCovSeries γ 1) -
            β * ‖∑ σ : Fin N → Bool,
              (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2 := by
      set M : DisorderSpace N P :=
        ∑ τ : Fin N → Bool, (gibbsMeasure γ β G).real {τ} • spinFeature (P := P) γ τ
      have h1 : (∑ σ : Fin N → Bool,
          β * (gibbsMeasure γ β G).real {σ} * ((N : ℝ) * pSpinCovSeries γ 1 -
            ⟪M, spinFeature (P := P) γ σ⟫)) =
          β * ((N : ℝ) * pSpinCovSeries γ 1) *
            (∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ}) -
          β * (∑ σ : Fin N → Bool,
            ⟪M, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ⟫) := by
        simp_rw [real_inner_smul_right]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        ring
      rw [h1, sum_gibbsSingleton, mul_one, ← inner_sum, real_inner_self_eq_norm_sq]
    simp_rw [hpt]
    rw [integral_sub (integrable_const _)
      ((integrable_norm_gibbsMeanFeature_sq hN hγ β).const_mul β),
      integral_const, integral_const_mul]
    simp
  have hfe_eq : freeEnergy N P γ = fun b ↦ (1 / (N : ℝ)) * ∫ G, F b G
      ∂stdGaussian (DisorderSpace N P) := funext (freeEnergy_def N P γ)
  rw [hfe_eq]
  refine (hparam.const_mul (1 / (N : ℝ))).congr_deriv ?_
  rw [hval]
  field_simp [hNne]

/-- Formula for `deriv (freeEnergy N P γ) β` via Gaussian integration by parts. -/
theorem deriv_freeEnergy_eq {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    (β : ℝ) :
    deriv (freeEnergy N P γ) β =
      β * pSpinCovSeries γ 1 -
        (β / (N : ℝ)) *
          ∫ G : DisorderSpace N P,
            ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2
            ∂stdGaussian (DisorderSpace N P) :=
  (hasDerivAt_freeEnergy hN hγ β).deriv

/-- Monotonicity of $\beta \mapsto \frac{1}{N}\mathbb{E}\log Z_N(\beta)$ on $[0, \infty)$. -/
theorem monotoneOn_freeEnergy {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    MonotoneOn (freeEnergy N P γ) (Ici 0) := by
  have hdiff : Differentiable ℝ (freeEnergy N P γ) := fun β ↦
    (hasDerivAt_freeEnergy hN hγ β).differentiableAt
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
    (fun β _ ↦ (hasDerivAt_freeEnergy hN hγ β).hasDerivWithinAt) fun β hβ ↦ ?_
  rw [interior_Ici, mem_Ioi] at hβ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hint_le : ∫ G : DisorderSpace N P,
        ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2
        ∂stdGaussian (DisorderSpace N P) ≤ (N : ℝ) * pSpinCovSeries γ 1 := by
    calc ∫ G : DisorderSpace N P,
          ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2
          ∂stdGaussian (DisorderSpace N P)
        ≤ ∫ _ : DisorderSpace N P, ((N : ℝ) * pSpinCovSeries γ 1)
            ∂stdGaussian (DisorderSpace N P) :=
          integral_mono (integrable_norm_gibbsMeanFeature_sq hN hγ β) (integrable_const _)
            (norm_gibbsMeanFeature_sq_le hN hγ β)
      _ = (N : ℝ) * pSpinCovSeries γ 1 := by simp
  have hmul_le : (β / (N : ℝ)) *
      ∫ G : DisorderSpace N P,
        ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2
        ∂stdGaussian (DisorderSpace N P) ≤ β * pSpinCovSeries γ 1 := by
    calc (β / (N : ℝ)) *
          ∫ G : DisorderSpace N P,
            ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2
            ∂stdGaussian (DisorderSpace N P)
        ≤ (β / (N : ℝ)) * ((N : ℝ) * pSpinCovSeries γ 1) :=
          mul_le_mul_of_nonneg_left hint_le (div_nonneg hβ.le hNpos.le)
      _ = β * pSpinCovSeries γ 1 := by field_simp [hNpos.ne']
  linarith

/-- Monotone decrease of the annealed free-energy deficit
$\frac{1}{N}\mathbb{E}\log Z_N(\beta) - (\frac{\beta^2 \xi(1)}{2} + \log 2)$ on $[0, \infty)$. -/
theorem antitoneOn_freeEnergy_sub_annealed {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) :
    AntitoneOn
      (fun β : ℝ ↦ freeEnergy N P γ β - (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2))
      (Ici 0) := by
  have hd (β : ℝ) : HasDerivAt
      (fun b : ℝ ↦ freeEnergy N P γ b - (b ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2))
      (-(β / (N : ℝ)) *
        ∫ G : DisorderSpace N P,
          ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2
          ∂stdGaussian (DisorderSpace N P)) β := by
    have hann : HasDerivAt (fun b : ℝ ↦ b ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)
        (β * pSpinCovSeries γ 1) β := by
      have hsq : HasDerivAt (fun b : ℝ ↦ b ^ 2) (2 * β) β := by
        simpa using hasDerivAt_pow 2 β
      refine ((hsq.mul_const (pSpinCovSeries γ 1 / 2)).add_const (Real.log 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun b ↦ by ring) |>.congr_deriv (by ring)
    exact ((hasDerivAt_freeEnergy hN hγ β).sub hann).congr_deriv (by ring)
  have hdiff : Differentiable ℝ
      (fun b : ℝ ↦ freeEnergy N P γ b - (b ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)) :=
    fun β ↦ (hd β).differentiableAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hdiff.continuous.continuousOn
    (fun β _ ↦ (hd β).hasDerivWithinAt) fun β hβ ↦ ?_
  rw [interior_Ici, mem_Ioi] at hβ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hint_nn : 0 ≤ ∫ G : DisorderSpace N P,
      ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2
      ∂stdGaussian (DisorderSpace N P) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hprod_nn : 0 ≤ (β / (N : ℝ)) *
      ∫ G : DisorderSpace N P,
        ‖∑ σ : Fin N → Bool, (gibbsMeasure γ β G).real {σ} • spinFeature (P := P) γ σ‖ ^ 2
        ∂stdGaussian (DisorderSpace N P) :=
    mul_nonneg (div_nonneg hβ.le hNpos.le) hint_nn
  linarith

/-- At $\beta = 0$, the normalized free energy equals $\log 2$ for every $N \ge 1$ and therefore
converges to its annealed value. -/
theorem hasAnnealedFreeEnergyLimit_zero (P : ℕ) (γ : ℕ → ℝ) :
    HasAnnealedFreeEnergyLimit P γ 0 := by
  rw [hasAnnealedFreeEnergyLimit_iff]
  have heq : ∀ᶠ N : ℕ in atTop,
      0 ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 = freeEnergy N P γ 0 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [freeEnergy_def]
    simp only [partitionFn_zero_beta, Real.log_pow, integral_const, probReal_univ, one_smul]
    field_simp [hNne]
    ring
  exact tendsto_const_nhds.congr' heq

/-- Nonnegativity $0 \le \beta_c$ of the critical inverse temperature. -/
theorem criticalInvTemp_nonneg (P : ℕ) (γ : ℕ → ℝ) :
    0 ≤ criticalInvTemp P γ := by
  rw [criticalInvTemp_def]
  by_cases hbdd : BddAbove {β : ℝ | 0 ≤ β ∧ HasAnnealedFreeEnergyLimit P γ β}
  · exact le_csSup hbdd ⟨le_rfl, hasAnnealedFreeEnergyLimit_zero P γ⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

private lemma le_sqrt_two_log_two_of_hasAnnealedFreeEnergyLimit {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ} (hβ : HasAnnealedFreeEnergyLimit P γ β) :
    β ≤ Real.sqrt (2 * Real.log 2 / pSpinCovSeries γ 1) := by
  by_contra hgt
  push Not at hgt
  rw [hasAnnealedFreeEnergyLimit_iff] at hβ
  have hξ_pos : 0 < pSpinCovSeries γ 1 := hγ.covSeries_one_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlim_le : β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 ≤
      β * Real.sqrt (2 * pSpinCovSeries γ 1 * Real.log 2) := by
    refine le_of_tendsto hβ ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact freeEnergy_le_sqrt_two_log_two hN hγ hgt
  have hsq_nonpos :
      (β * Real.sqrt (pSpinCovSeries γ 1) - Real.sqrt (2 * Real.log 2)) ^ 2 ≤ 0 := by
    have h1 : (Real.sqrt (pSpinCovSeries γ 1)) ^ 2 = pSpinCovSeries γ 1 :=
      Real.sq_sqrt hξ_pos.le
    have h2 : (Real.sqrt (2 * Real.log 2)) ^ 2 = 2 * Real.log 2 :=
      Real.sq_sqrt (mul_nonneg zero_le_two hlog2_pos.le)
    have h3 : Real.sqrt (pSpinCovSeries γ 1) * Real.sqrt (2 * Real.log 2) =
        Real.sqrt (2 * pSpinCovSeries γ 1 * Real.log 2) := by
      rw [← Real.sqrt_mul hξ_pos.le]
      congr 1
      ring
    have hexpand :
        (β * Real.sqrt (pSpinCovSeries γ 1) - Real.sqrt (2 * Real.log 2)) ^ 2 =
          β ^ 2 * pSpinCovSeries γ 1 -
            2 * β * Real.sqrt (2 * pSpinCovSeries γ 1 * Real.log 2) + 2 * Real.log 2 := by
      calc (β * Real.sqrt (pSpinCovSeries γ 1) - Real.sqrt (2 * Real.log 2)) ^ 2
          = β ^ 2 * (Real.sqrt (pSpinCovSeries γ 1)) ^ 2 -
              2 * β * (Real.sqrt (pSpinCovSeries γ 1) * Real.sqrt (2 * Real.log 2)) +
              (Real.sqrt (2 * Real.log 2)) ^ 2 := by ring
        _ = β ^ 2 * pSpinCovSeries γ 1 -
              2 * β * Real.sqrt (2 * pSpinCovSeries γ 1 * Real.log 2) + 2 * Real.log 2 := by
            rw [h1, h2, h3]
    linarith
  have heq_zero : β * Real.sqrt (pSpinCovSeries γ 1) - Real.sqrt (2 * Real.log 2) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _))
  have hβ_eq : β = Real.sqrt (2 * Real.log 2 / pSpinCovSeries γ 1) := by
    rw [Real.sqrt_div (mul_nonneg zero_le_two hlog2_pos.le)]
    exact eq_div_of_mul_eq (Real.sqrt_pos.mpr hξ_pos).ne' (sub_eq_zero.mp heq_zero)
  linarith

private lemma bddAbove_annealedSet {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    BddAbove {β : ℝ | 0 ≤ β ∧ HasAnnealedFreeEnergyLimit P γ β} :=
  ⟨Real.sqrt (2 * Real.log 2 / pSpinCovSeries γ 1),
    fun _ h ↦ le_sqrt_two_log_two_of_hasAnnealedFreeEnergyLimit hγ h.2⟩

/-- Fractional-moment upper bound $\beta_c \le \sqrt{2 \log 2 / \xi(1)}$ for any finite mixture. -/
theorem criticalInvTemp_le_sqrt_two_log_two {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    criticalInvTemp P γ ≤ Real.sqrt (2 * Real.log 2 / pSpinCovSeries γ 1) := by
  rw [criticalInvTemp_def]
  exact csSup_le ⟨0, le_rfl, hasAnnealedFreeEnergyLimit_zero P γ⟩
    fun _ h ↦ le_sqrt_two_log_two_of_hasAnnealedFreeEnergyLimit hγ h.2

/-- Pure $p$-spin upper bound $\beta_c(p) \le \sqrt{2 \log 2}$ for $p \ge 2$. -/
theorem criticalInvTemp_purePSpin_le {p : ℕ} (hp : 2 ≤ p) :
    criticalInvTemp p (purePSpinWeights p) ≤ Real.sqrt (2 * Real.log 2) := by
  simpa [pSpinCovSeries_purePSpinWeights hp] using
    criticalInvTemp_le_sqrt_two_log_two (isFiniteMixture_purePSpinWeights hp)

/-- Downward closure of `HasAnnealedFreeEnergyLimit` on $[0, \infty)$: if the annealed free-energy
limit holds at $\beta_2 \ge \beta_1 \ge 0$, then it holds at $\beta_1$. -/
theorem hasAnnealedFreeEnergyLimit_of_le {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂)
    (h₂ : HasAnnealedFreeEnergyLimit P γ β₂) :
    HasAnnealedFreeEnergyLimit P γ β₁ := by
  rw [hasAnnealedFreeEnergyLimit_iff] at h₂ ⊢
  have hdiff₂ : Tendsto
      (fun N : ℕ ↦ freeEnergy N P γ β₂ - (β₂ ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2))
      atTop (𝓝 0) := by
    convert h₂.sub_const (β₂ ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)
    simp
  have hdiff₁ : Tendsto
      (fun N : ℕ ↦ freeEnergy N P γ β₁ - (β₁ ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdiff₂ tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact antitoneOn_freeEnergy_sub_annealed hN hγ hβ₁ (hβ₁.trans hβ₁₂) hβ₁₂
    · filter_upwards [eventually_ge_atTop 1] with N hN
      linarith [freeEnergy_le_annealed hN hγ β₁]
  convert hdiff₁.add_const (β₁ ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2) using 1 <;> simp

/-- Every $\beta \in [0, \beta_c)$ satisfies the annealed free-energy limit. -/
theorem hasAnnealedFreeEnergyLimit_of_lt_criticalInvTemp {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < criticalInvTemp P γ) :
    HasAnnealedFreeEnergyLimit P γ β := by
  rw [criticalInvTemp_def] at hβ
  obtain ⟨β', hβ'_mem, hlt⟩ := (lt_csSup_iff (bddAbove_annealedSet hγ)
    ⟨0, le_rfl, hasAnnealedFreeEnergyLimit_zero P γ⟩).mp hβ
  exact hasAnnealedFreeEnergyLimit_of_le hγ hβ0 hlt.le hβ'_mem.2

end Papers.arxiv_2412_03511
