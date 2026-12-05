module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fritz Gesztesy, Michael M. H. Pang, and Jonathan Stanfill,
"Logarithmic Refinements of a Power Weighted Hardy--Rellich-Type Inequality",
arXiv:2407.05212 (v1, 2024-07-06 preprint), https://arxiv.org/abs/2407.05212v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.IteratedLog
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2407_05212.Defs
public import Papers.arxiv_2407_05212.OptimalityRadial

import PaperLib.Analysis.Sobolev.HalfLineRellich.LogHardy
import Papers.arxiv_2407_05212.LaplacianParseval
import Papers.arxiv_2407_05212.LogHardyRellich
import Papers.arxiv_2407_05212.SphericalModes

/-!
# Optimality of $A_{n,\gamma}$ in the Logarithmic Hardy--Rellich Inequality

This module proves the optimality statement in Theorem 2.3 of `arXiv:2407.05212v1`: excluding the
two cases $(\alpha)$ $n = 2, \gamma = 2$ and $(\beta)$ $n = 3, \gamma = 1$, the constant
$A_{n,\gamma}$ on the right-hand side of the logarithmic power-weighted Hardy--Rellich inequality
`(2.7a)` on $B_n(0; R)$ is sharp. Using the single-mode test functions
$g_m(r, \theta) = \widehat{f}_m(r)\,\varphi_{j_0, 0}(\theta) \in
C_0^\infty(B_n(0; R) \setminus \{0\})$ attached to a minimizing angular momentum $j_0$, the
Rayleigh quotient converges to $A_{n,\gamma}$ while both normalized logarithmic remainder terms
converge to $0$ as $m \to \infty$.

## Main declarations

* `Papers.arxiv_2407_05212.ball_gradNormSq_weight_optTestFun`,
  `Papers.arxiv_2407_05212.ball_laplacian_sq_weight_optTestFun`: single-mode evaluation of the
  weighted gradient and Laplacian integrals of `optTestFun n γ R j ℓ m`.
* `Papers.arxiv_2407_05212.tendsto_optTestFun_rayleighQuotient`: convergence of the weighted
  Hardy--Rellich Rayleigh quotient of `optTestFun n γ R j ℓ m` to $\alpha_{n,\gamma,\lambda_j}$
  whenever $\frac{(n + \gamma - 4)^2}{4} + \lambda_j > 0$.
* `Papers.arxiv_2407_05212.tendsto_optTestFun_logRemainder_quotients`: vanishing of both
  normalized logarithmic remainder quotients of `optTestFun n γ R j ℓ m` as $m \to \infty$.
* `Papers.arxiv_2407_05212.hardyRellichConst_optimal`,
  `Papers.arxiv_2407_05212.hardyRellichConst_optimal_testFunction`: sharp optimality of
  $A_{n,\gamma}$ in `(2.7a)` for all $(n, \gamma)$ with $n \ge 2$ outside $(2, 2)$ and $(3, 1)$.

## Source correspondence

* `main.tex` (`arXiv:2407.05212v1`, Section 2, proof of
  `\label{t2.3}` optimality):
  * `(2.14)`–`(2.18)`: `Papers.arxiv_2407_05212.tendsto_optTestFun_rayleighQuotient`,
    `Papers.arxiv_2407_05212.tendsto_optTestFun_logRemainder_quotients`.
  * Optimality conclusion of `\label{t2.3}`:
    `Papers.arxiv_2407_05212.hardyRellichConst_optimal`,
    `Papers.arxiv_2407_05212.hardyRellichConst_optimal_testFunction`.

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Manifold Metric Module Set Topology
open scoped ContDiff Distributions InnerProductSpace Laplacian Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2407_05212

open MeasureTheory PaperLib.MeasureTheory

section ModeEvaluations

private lemma integral_optRadialProfile_mode_collapse {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) {R : ℝ}
    (hR : 0 < R) (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (m : ℕ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 R)) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      g ‖x‖ * gradNormSq (optTestFun n γ R j ℓ m) x) =
      ∫ r in Ioo (0 : ℝ) R, g r *
        (‖deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
          sphericalHarmonicEigenvalue n j *
            ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m r‖ ^ 2 * r ^ ((n : ℝ) - 3)) := by
  have hf_cd := contDiff_optTestFun n γ hR j ℓ m
  obtain ⟨hf_supp, hf_ts⟩ := hasCompactSupport_and_tsupport_optTestFun n γ hR j ℓ m
  have hsum := hasSum_integral_ball_gradNormSq hn hR (hf_cd.of_le (by simp)) hf_supp hf_ts hg
  have hsingle : HasSum (fun j' : ℕ ↦ if j' = j then
      ∫ r in Ioo (0 : ℝ) R, g r *
        (‖deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
          sphericalHarmonicEigenvalue n j *
            ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m r‖ ^ 2 * r ^ ((n : ℝ) - 3))
      else 0)
      (∫ r in Ioo (0 : ℝ) R, g r *
        (‖deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
          sphericalHarmonicEigenvalue n j *
            ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m r‖ ^ 2 * r ^ ((n : ℝ) - 3))) := by
    simpa only [↓reduceIte] using
      (hasSum_single j fun j' hj' ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hj'))
  have hterm_eq : (fun j' : ℕ ↦ ∑ ℓ' : Fin (sphericalHarmonicMultiplicity n j'),
      ∫ r in Ioo (0 : ℝ) R, g r *
        (‖deriv (sphericalFourierMode n (optTestFun n γ R j ℓ m) j' ℓ') r‖ ^ 2 *
            r ^ ((n : ℝ) - 1) +
          sphericalHarmonicEigenvalue n j' *
            ‖sphericalFourierMode n (optTestFun n γ R j ℓ m) j' ℓ' r‖ ^ 2 *
            r ^ ((n : ℝ) - 3))) =
      fun j' : ℕ ↦ if j' = j then
        ∫ r in Ioo (0 : ℝ) R, g r *
          (‖deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
            sphericalHarmonicEigenvalue n j *
              ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m r‖ ^ 2 * r ^ ((n : ℝ) - 3))
      else 0 := by
    ext j'
    by_cases hj' : j' = j
    · subst j'
      simp only [↓reduceIte]
      have hsingle_l : HasSum (fun ℓ' : Fin (sphericalHarmonicMultiplicity n j) ↦
          if ℓ' = ℓ then
            ∫ r in Ioo (0 : ℝ) R, g r *
              (‖deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2 *
                  r ^ ((n : ℝ) - 1) +
                sphericalHarmonicEigenvalue n j *
                  ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m r‖ ^ 2 * r ^ ((n : ℝ) - 3))
          else 0)
          (∫ r in Ioo (0 : ℝ) R, g r *
            (‖deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
              sphericalHarmonicEigenvalue n j *
                ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m r‖ ^ 2 * r ^ ((n : ℝ) - 3))) := by
        simpa only [↓reduceIte] using
          (hasSum_single ℓ fun ℓ' hℓ' ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ'))
      rw [← hsingle_l.tsum_eq, tsum_fintype]
      refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
      by_cases hℓ' : ℓ' = ℓ
      · subst ℓ'
        simp only [↓reduceIte]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j ℓ hr.1,
          deriv_sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j ℓ hr.1]
        simp
      · simp only [hℓ', ↓reduceIte]
        have hne : (⟨j, ℓ'⟩ : Σ d : ℕ, Fin (sphericalHarmonicMultiplicity n d)) ≠ ⟨j, ℓ⟩ :=
          fun h ↦ hℓ' (eq_of_heq (Sigma.ext_iff.mp h).2)
        have hzero : ∫ r in Ioo (0 : ℝ) R, g r *
            (‖deriv (sphericalFourierMode n (optTestFun n γ R j ℓ m) j ℓ') r‖ ^ 2 *
                r ^ ((n : ℝ) - 1) +
              sphericalHarmonicEigenvalue n j *
                ‖sphericalFourierMode n (optTestFun n γ R j ℓ m) j ℓ' r‖ ^ 2 *
                r ^ ((n : ℝ) - 3)) =
            ∫ _ in Ioo (0 : ℝ) R, (0 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          rw [sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j ℓ' hr.1,
            deriv_sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j ℓ' hr.1,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          simp
        rw [hzero, integral_zero]
    · simp only [hj', ↓reduceIte]
      refine Finset.sum_eq_zero fun ℓ' _ ↦ ?_
      have hne : (⟨j', ℓ'⟩ : Σ d : ℕ, Fin (sphericalHarmonicMultiplicity n d)) ≠ ⟨j, ℓ⟩ :=
        fun h ↦ hj' (congrArg Sigma.fst h)
      have hzero : ∫ r in Ioo (0 : ℝ) R, g r *
          (‖deriv (sphericalFourierMode n (optTestFun n γ R j ℓ m) j' ℓ') r‖ ^ 2 *
              r ^ ((n : ℝ) - 1) +
            sphericalHarmonicEigenvalue n j' *
              ‖sphericalFourierMode n (optTestFun n γ R j ℓ m) j' ℓ' r‖ ^ 2 *
              r ^ ((n : ℝ) - 3)) =
          ∫ _ in Ioo (0 : ℝ) R, (0 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j' ℓ' hr.1,
          deriv_sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j' ℓ' hr.1,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        simp
      rw [hzero, integral_zero]
  rw [hterm_eq] at hsum
  exact hsum.unique hsingle

/-- Exact single-mode evaluation of
$\int_{B_n(0;R)} |x|^{\gamma - 2}
|\nabla(\mathrm{optTestFun}\ n\ \gamma\ R\ j\ \ell\ m)(x)|^2\,d^n x$. -/
theorem ball_gradNormSq_weight_optTestFun {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) {R : ℝ} (hR : 0 < R)
    (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (m : ℕ) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j ℓ m) x) =
      (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) *
        ‖deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2) +
      sphericalHarmonicEigenvalue n j *
        (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) *
          ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m r‖ ^ 2) := by
  have hg : ContinuousOn (fun r : ℝ ↦ r ^ (γ - 2)) (Ioo 0 R) :=
    (continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
      fun _ hr ↦ Or.inl hr.1.ne'
  rw [integral_optRadialProfile_mode_collapse hn γ hR j ℓ m hg]
  set f := optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m
  have hf_cd := contDiff_optRadialProfile ((4 - γ - (n : ℝ)) / 2) hR m
  obtain ⟨hf_supp, hf_ts⟩ :=
    hasCompactSupport_and_tsupport_optRadialProfile ((4 - γ - (n : ℝ)) / 2) hR m
  obtain ⟨a, b, ha, _, hbR, hts⟩ := exists_pos_Ioo_subset_of_tsupport_subset_Ioo hR hf_supp hf_ts
  have hIcc : Icc a b ⊆ Ioo 0 R :=
    fun r hr ↦ ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hbR⟩
  have hf0 : ∀ r, r ∉ Ioo a b → f r = 0 ∧ deriv f r = 0 := fun r hr ↦ by
    have hev : f =ᶠ[𝓝 r] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hr (hts hm)
    exact ⟨hev.eq_of_nhds, by simpa using hev.deriv_eq⟩
  have hi1 : IntegrableOn (fun r : ℝ ↦ r ^ (γ + (n : ℝ) - 3) * ‖deriv f r‖ ^ 2)
      (Ioo 0 R) volume :=
    (((((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
        fun _ hr ↦ Or.inl hr.1.ne').mono hIcc
      |>.mul ((hf_cd.continuous_deriv (by simp)).norm.pow 2).continuousOn).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self).of_forall_sdiff_eq_zero measurableSet_Ioo
      fun r hr ↦ by
        dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq]
        rw [(hf0 r fun hm ↦ hr.2 ⟨hm.1, hm.2.le⟩).2, norm_zero, sq, mul_zero, mul_zero]
  have hi0 : IntegrableOn (fun r : ℝ ↦ sphericalHarmonicEigenvalue n j *
        (r ^ (γ + (n : ℝ) - 5) * ‖f r‖ ^ 2)) (Ioo 0 R) volume :=
    ((continuousOn_const.mul
      ((((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
        fun _ hr ↦ Or.inl hr.1.ne').mono hIcc).mul
        (hf_cd.continuous.norm.pow 2).continuousOn)).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self |>.of_forall_sdiff_eq_zero measurableSet_Ioo fun r hr ↦ by
        dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq]
        change sphericalHarmonicEigenvalue n j * (r ^ (γ + (n : ℝ) - 5) * ‖f r‖ ^ 2) = 0
        rw [(hf0 r fun hm ↦ hr.2 ⟨hm.1, hm.2.le⟩).1, norm_zero, sq, mul_zero, mul_zero, mul_zero]
  rw [← integral_const_mul, ← integral_add hi1 hi0]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hp1 : r ^ (γ - 2) * r ^ ((n : ℝ) - 1) = r ^ (γ + (n : ℝ) - 3) := by
    rw [← Real.rpow_add hr.1]; congr 1; ring
  have hp2 : r ^ (γ - 2) * r ^ ((n : ℝ) - 3) = r ^ (γ + (n : ℝ) - 5) := by
    rw [← Real.rpow_add hr.1]; congr 1; ring
  calc r ^ (γ - 2) * (‖deriv f r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
          sphericalHarmonicEigenvalue n j * ‖f r‖ ^ 2 * r ^ ((n : ℝ) - 3))
      = (r ^ (γ - 2) * r ^ ((n : ℝ) - 1)) * ‖deriv f r‖ ^ 2 +
          sphericalHarmonicEigenvalue n j * ((r ^ (γ - 2) * r ^ ((n : ℝ) - 3)) * ‖f r‖ ^ 2) := by
        ring
    _ = r ^ (γ + (n : ℝ) - 3) * ‖deriv f r‖ ^ 2 +
          sphericalHarmonicEigenvalue n j * (r ^ (γ + (n : ℝ) - 5) * ‖f r‖ ^ 2) := by
        rw [hp1, hp2]

/-- Exact single-mode evaluation of
$\int_{B_n(0;R)} |x|^\gamma
|(-\Delta(\mathrm{optTestFun}\ n\ \gamma\ R\ j\ \ell\ m))(x)|^2\,d^n x$. -/
theorem ball_laplacian_sq_weight_optTestFun {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) {R : ℝ} (hR : 0 < R)
    (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (m : ℕ) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      ‖x‖ ^ γ * ‖-(Δ (optTestFun n γ R j ℓ m) x)‖ ^ 2) =
      (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) *
        ‖iteratedDeriv 2 (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2) +
      (2 * sphericalHarmonicEigenvalue n j + ((n : ℝ) - 1) * (1 - γ)) *
        (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) *
          ‖deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2) +
      sphericalHarmonicEigenvalue n j *
        (sphericalHarmonicEigenvalue n j + (γ + (n : ℝ) - 4) * (2 - γ)) *
        (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) *
          ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m r‖ ^ 2) := by
  have hf_cd := contDiff_optTestFun n γ hR j ℓ m
  obtain ⟨hf_supp, hf_ts⟩ := hasCompactSupport_and_tsupport_optTestFun n γ hR j ℓ m
  have hsum := hasSum_integral_ball_laplacian_sq hn hR γ (hf_cd.of_le (by simp)) hf_supp hf_ts
  set rhs_j :=
    (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) *
      ‖iteratedDeriv 2 (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2) +
    (2 * sphericalHarmonicEigenvalue n j + ((n : ℝ) - 1) * (1 - γ)) *
      (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) *
        ‖deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2) +
    sphericalHarmonicEigenvalue n j *
      (sphericalHarmonicEigenvalue n j + (γ + (n : ℝ) - 4) * (2 - γ)) *
      (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) *
        ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m r‖ ^ 2)
  have hsingle : HasSum (fun j' : ℕ ↦ if j' = j then rhs_j else 0) rhs_j := by
    simpa only [↓reduceIte] using
      (hasSum_single j fun j' hj' ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hj'))
  have hterm_eq : (fun j' : ℕ ↦ ∑ ℓ' : Fin (sphericalHarmonicMultiplicity n j'),
      ((∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) *
          ‖iteratedDeriv 2 (sphericalFourierMode n (optTestFun n γ R j ℓ m) j' ℓ') r‖ ^ 2) +
        (2 * sphericalHarmonicEigenvalue n j' + ((n : ℝ) - 1) * (1 - γ)) *
          (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) *
            ‖deriv (sphericalFourierMode n (optTestFun n γ R j ℓ m) j' ℓ') r‖ ^ 2) +
        sphericalHarmonicEigenvalue n j' *
          (sphericalHarmonicEigenvalue n j' + (γ + (n : ℝ) - 4) * (2 - γ)) *
          (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) *
            ‖sphericalFourierMode n (optTestFun n γ R j ℓ m) j' ℓ' r‖ ^ 2))) =
      fun j' : ℕ ↦ if j' = j then rhs_j else 0 := by
    ext j'
    by_cases hj' : j' = j
    · subst j'
      simp only [↓reduceIte]
      have hsingle_l : HasSum (fun ℓ' : Fin (sphericalHarmonicMultiplicity n j) ↦
          if ℓ' = ℓ then rhs_j else 0) rhs_j := by
        simpa only [↓reduceIte] using
          (hasSum_single ℓ fun ℓ' hℓ' ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ'))
      rw [← hsingle_l.tsum_eq, tsum_fintype]
      refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
      by_cases hℓ' : ℓ' = ℓ
      · subst ℓ'
        simp only [↓reduceIte, rhs_j]
        have hi2 : (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) *
              ‖iteratedDeriv 2 (sphericalFourierMode n (optTestFun n γ R j ℓ m) j ℓ) r‖ ^ 2) =
            ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) *
              ‖iteratedDeriv 2 (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2 :=
          setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
            rw [iteratedDeriv_two_sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j ℓ hr.1]
            simp
        have hi1 : (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) *
              ‖deriv (sphericalFourierMode n (optTestFun n γ R j ℓ m) j ℓ) r‖ ^ 2) =
            ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) *
              ‖deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2 :=
          setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
            rw [deriv_sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j ℓ hr.1]
            simp
        have hi0 : (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) *
              ‖sphericalFourierMode n (optTestFun n γ R j ℓ m) j ℓ r‖ ^ 2) =
            ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) *
              ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m r‖ ^ 2 :=
          setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
            rw [sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j ℓ hr.1]
            simp
        rw [hi2, hi1, hi0]
      · simp only [hℓ', ↓reduceIte]
        have hne : (⟨j, ℓ'⟩ : Σ d : ℕ, Fin (sphericalHarmonicMultiplicity n d)) ≠ ⟨j, ℓ⟩ :=
          fun h ↦ hℓ' (eq_of_heq (Sigma.ext_iff.mp h).2)
        have h2 : (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) *
              ‖iteratedDeriv 2
                (sphericalFourierMode n (optTestFun n γ R j ℓ m) j ℓ') r‖ ^ 2) = 0 := by
          rw [setIntegral_eq_zero_of_forall_eq_zero]
          intro r hr
          rw [iteratedDeriv_two_sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j ℓ' hr.1,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          simp
        have h1 : (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) *
              ‖deriv (sphericalFourierMode n (optTestFun n γ R j ℓ m) j ℓ') r‖ ^ 2) = 0 := by
          rw [setIntegral_eq_zero_of_forall_eq_zero]
          intro r hr
          rw [deriv_sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j ℓ' hr.1,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          simp
        have h0 : (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) *
              ‖sphericalFourierMode n (optTestFun n γ R j ℓ m) j ℓ' r‖ ^ 2) = 0 := by
          rw [setIntegral_eq_zero_of_forall_eq_zero]
          intro r hr
          rw [sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j ℓ' hr.1,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          simp
        rw [h2, h1, h0]
        ring
    · simp only [hj', ↓reduceIte]
      refine Finset.sum_eq_zero fun ℓ' _ ↦ ?_
      have hne : (⟨j', ℓ'⟩ : Σ d : ℕ, Fin (sphericalHarmonicMultiplicity n d)) ≠ ⟨j, ℓ⟩ :=
        fun h ↦ hj' (congrArg Sigma.fst h)
      have h2 : (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) *
            ‖iteratedDeriv 2
              (sphericalFourierMode n (optTestFun n γ R j ℓ m) j' ℓ') r‖ ^ 2) = 0 := by
        rw [setIntegral_eq_zero_of_forall_eq_zero]
        intro r hr
        rw [iteratedDeriv_two_sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j' ℓ' hr.1,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        simp
      have h1 : (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) *
            ‖deriv (sphericalFourierMode n (optTestFun n γ R j ℓ m) j' ℓ') r‖ ^ 2) = 0 := by
        rw [setIntegral_eq_zero_of_forall_eq_zero]
        intro r hr
        rw [deriv_sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j' ℓ' hr.1,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        simp
      have h0 : (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) *
            ‖sphericalFourierMode n (optTestFun n γ R j ℓ m) j' ℓ' r‖ ^ 2) = 0 := by
        rw [setIntegral_eq_zero_of_forall_eq_zero]
        intro r hr
        rw [sphericalFourierMode_optTestFun (by omega) γ R j ℓ m j' ℓ' hr.1,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        simp
      rw [h2, h1, h0]
      ring
  rw [hterm_eq] at hsum
  exact hsum.unique hsingle

end ModeEvaluations

section Limits

/-- Convergence of the weighted Hardy--Rellich Rayleigh quotient of `optTestFun n γ R j ℓ m` to
$\alpha_{n,\gamma,\lambda_j}$ as $m \to \infty$ whenever
$\frac{(n + \gamma - 4)^2}{4} + \lambda_j > 0$. -/
theorem tendsto_optTestFun_rayleighQuotient {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) {R : ℝ} (hR : 0 < R)
    (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j))
    (hden : 0 < ((n : ℝ) + γ - 4) ^ 2 / 4 + sphericalHarmonicEigenvalue n j) :
    Tendsto (fun m : ℕ ↦
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ γ * ‖-(Δ (optTestFun n γ R j ℓ m) x)‖ ^ 2) /
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j ℓ m) x))
      atTop (𝓝 (hardyRellichModeCoeff n γ j)) := by
  let f := optRadialProfile ((4 - γ - (n : ℝ)) / 2) R
  let D : ℕ → ℝ := fun m ↦ ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) * ‖f m r‖ ^ 2
  let N1 : ℕ → ℝ := fun m ↦ ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) * ‖deriv (f m) r‖ ^ 2
  let N2 : ℕ → ℝ := fun m ↦
    ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) * ‖iteratedDeriv 2 (f m) r‖ ^ 2
  have hD_pos : ∀ m : ℕ, 0 < D m := fun m ↦ optRadialProfile_pos_norm_sq_integral hR n γ m
  have hq1 : Tendsto (fun m : ℕ ↦ N1 m / D m) atTop (𝓝 ((4 - γ - (n : ℝ)) ^ 2 / 4)) :=
    tendsto_optRadialProfile_first_quotient hR n γ
  have hq2 : Tendsto (fun m : ℕ ↦ N2 m / D m) atTop
      (𝓝 (((2 - γ - (n : ℝ)) ^ 2 * (4 - γ - (n : ℝ)) ^ 2) / 16)) :=
    tendsto_optRadialProfile_second_quotient hR n γ
  set lam : ℝ := sphericalHarmonicEigenvalue n j
  set d : ℝ := (n : ℝ)
  have hnum_q : Tendsto (fun m : ℕ ↦
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ γ * ‖-(Δ (optTestFun n γ R j ℓ m) x)‖ ^ 2) / D m)
      atTop (𝓝 ((((2 - γ - d) ^ 2 * (4 - γ - d) ^ 2) / 16) +
        (2 * lam + (d - 1) * (1 - γ)) * ((4 - γ - d) ^ 2 / 4) +
        lam * (lam + (γ + d - 4) * (2 - γ)))) := by
    have heq : (fun m : ℕ ↦
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ γ * ‖-(Δ (optTestFun n γ R j ℓ m) x)‖ ^ 2) / D m) =
        fun m : ℕ ↦ N2 m / D m + (2 * lam + (d - 1) * (1 - γ)) * (N1 m / D m) +
          lam * (lam + (γ + d - 4) * (2 - γ)) := by
      ext m
      rw [ball_laplacian_sq_weight_optTestFun hn γ hR j ℓ m]
      change (N2 m + (2 * lam + (d - 1) * (1 - γ)) * N1 m +
        lam * (lam + (γ + d - 4) * (2 - γ)) * D m) / D m = _
      have hDm := (hD_pos m).ne'
      field_simp [hDm]
    rw [heq]
    exact (hq2.add (hq1.const_mul _)).add tendsto_const_nhds
  have hden_q : Tendsto (fun m : ℕ ↦
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j ℓ m) x) / D m)
      atTop (𝓝 ((4 - γ - d) ^ 2 / 4 + lam)) := by
    have heq : (fun m : ℕ ↦
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j ℓ m) x) / D m) =
        fun m : ℕ ↦ N1 m / D m + lam := by
      ext m
      rw [ball_gradNormSq_weight_optTestFun hn γ hR j ℓ m]
      change (N1 m + lam * D m) / D m = _
      have hDm := (hD_pos m).ne'
      field_simp [hDm]
    rw [heq]
    exact hq1.add tendsto_const_nhds
  have hden_lim : (4 - γ - d) ^ 2 / 4 + lam = (d + γ - 4) ^ 2 / 4 + lam := by ring
  rw [hden_lim] at hden_q
  have hquot_eq : ∀ m : ℕ,
      ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ γ * ‖-(Δ (optTestFun n γ R j ℓ m) x)‖ ^ 2) / D m) /
      ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j ℓ m) x) / D m) =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ γ * ‖-(Δ (optTestFun n γ R j ℓ m) x)‖ ^ 2) /
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j ℓ m) x) := fun m ↦
    div_div_div_cancel_right₀ (hD_pos m).ne' _ _
  have hdiv := (hnum_q.div hden_q hden.ne').congr hquot_eq
  have hlim_eq :
      ((((2 - γ - d) ^ 2 * (4 - γ - d) ^ 2) / 16) +
        (2 * lam + (d - 1) * (1 - γ)) * ((4 - γ - d) ^ 2 / 4) +
        lam * (lam + (γ + d - 4) * (2 - γ))) / ((d + γ - 4) ^ 2 / 4 + lam) =
      hardyRellichModeCoeff n γ j := by
    have hnum_alg :
        (((2 - γ - d) ^ 2 * (4 - γ - d) ^ 2) / 16) +
          (2 * lam + (d - 1) * (1 - γ)) * ((4 - γ - d) ^ 2 / 4) +
          lam * (lam + (γ + d - 4) * (2 - γ)) =
        ((d + γ - 4) * (d - γ) / 4 + lam) ^ 2 := by ring
    rw [hnum_alg]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hardyRellichModeCoeff_zero]
      have hlam0 : lam = 0 := sphericalHarmonicEigenvalue_zero n
      rw [hlam0, add_zero] at hden ⊢
      have hne4 : d + γ - 4 ≠ 0 := by
        intro h0
        rw [h0] at hden
        norm_num at hden
      have hne_sq : (d + γ - 4) ^ 2 / 4 ≠ 0 := by positivity
      field_simp [hne_sq]
      ring
    · rw [hardyRellichModeCoeff_of_pos n γ hj]
  rwa [hlim_eq] at hdiv

private lemma optRadialProfile_eq_zero_of_ge_hi {a r₀ : ℝ} (hr₀ : 0 < r₀) (m : ℕ) {r : ℝ}
    (hr : r₀ * Real.exp (-((m : ℝ) + 1) / 2 - 1) ≤ r) :
    optRadialProfile a r₀ m r = 0 := by
  set s : ℝ := (m : ℝ) + 1
  have hs : 0 < s := by dsimp [s]; positivity
  have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos hr₀ (Real.exp_pos _)) hr
  rw [optRadialProfile_of_pos a r₀ m hr_pos]
  set u : ℝ := (Real.log r + (s + 1 - Real.log r₀)) / s
  have hu_eq : (Real.log r + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1) = u := by
    dsimp [u, s]; ring
  rw [hu_eq]
  have hlog_ge : Real.log r₀ + (-s / 2 - 1) ≤ Real.log r := by
    have h1 := Real.log_le_log (mul_pos hr₀ (Real.exp_pos _)) hr
    rwa [Real.log_mul hr₀.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
  have hu_ge : 1 / 2 ≤ u := by
    dsimp [u]
    rw [le_div_iff₀ hs]
    linarith
  rcases eq_or_lt_of_le hu_ge with hu_half | hu_gt
  · rw [← hu_half]
    have hb0 : optBump (1 / 2 : ℝ) = 0 := optBump.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_of_nonneg (by norm_num)]; rfl)
    rw [hb0, mul_zero]
  · have hnot : u ∉ tsupport (optBump : ℝ → ℝ) := by
      rw [tsupport_optBump_eq, mem_Icc, not_and_or]
      exact Or.inr (not_le.mpr hu_gt)
    rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

private lemma tendsto_iteratedLogRecipSqSum_bound (N : ℕ) {R η : ℝ}
    (hη : Real.iteratedExp N 0 * R ≤ η) :
    ∃ B : ℕ → ℝ, (∀ m : ℕ, 0 ≤ B m) ∧ Tendsto B atTop (𝓝 0) ∧
      ∀ m : ℕ, ∀ r ∈ Ioo (0 : ℝ) (R * Real.exp (-((m : ℝ) + 1) / 2 - 1)),
        iteratedLogRecipSqSum N η r ≤ B m := by
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, tendsto_const_nhds, fun _ r _ ↦ ?_⟩
    simp
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    let M : ℕ → ℝ := fun m ↦ Real.iteratedExp N 0 * Real.exp (((m : ℝ) + 1) / 2 + 1)
    let B : ℕ → ℝ := fun m ↦
      ∑ k ∈ Finset.Icc 1 N, (Real.iteratedLogProduct k (M m))⁻¹ ^ 2
    have hM_tendsto : Tendsto M atTop atTop := by
      have hexp_t : Tendsto (fun m : ℕ ↦ Real.exp (((m : ℝ) + 1) / 2 + 1)) atTop atTop :=
        Real.tendsto_exp_atTop.comp <|
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
            (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
      exact Tendsto.const_mul_atTop (Real.iteratedExp_pos hN1 0) hexp_t
    have hB_nn : ∀ m : ℕ, 0 ≤ B m := fun m ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hB_lim : Tendsto B atTop (𝓝 0) := by
      have hsum_lim : ∀ S : Finset ℕ, (∀ k ∈ S, 1 ≤ k) →
          Tendsto (fun m : ℕ ↦ ∑ k ∈ S, (Real.iteratedLogProduct k (M m))⁻¹ ^ 2) atTop (𝓝 0) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.sum_empty]
          exact tendsto_const_nhds
        | @insert k s hk ih =>
          intro hS
          simp_rw [Finset.sum_insert hk]
          have hk1 : 1 ≤ k := hS k (Finset.mem_insert_self k s)
          have hp_lim := (Real.tendsto_iteratedLogProduct_atTop hk1).comp hM_tendsto
          have hinv_lim := tendsto_inv_atTop_zero.comp hp_lim
          have hterm : Tendsto (fun m : ℕ ↦ (Real.iteratedLogProduct k (M m))⁻¹ ^ 2)
              atTop (𝓝 0) := by
            simpa using hinv_lim.pow 2
          simpa using hterm.add (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
      exact hsum_lim (Finset.Icc 1 N) fun k hk ↦ (Finset.mem_Icc.mp hk).1
    refine ⟨B, hB_nn, hB_lim, fun m r hr ↦ ?_⟩
    rw [iteratedLogRecipSqSum_eq_sum_prod]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hM_gt_N : Real.iteratedExp N 0 < M m := by
      have hpos_e : 0 < Real.iteratedExp N 0 := Real.iteratedExp_pos hN1 0
      have hexp_gt1 : 1 < Real.exp (((m : ℝ) + 1) / 2 + 1) :=
        Real.one_lt_exp_iff.mpr (by positivity)
      calc Real.iteratedExp N 0 = Real.iteratedExp N 0 * 1 := (mul_one _).symm
        _ < Real.iteratedExp N 0 * Real.exp (((m : ℝ) + 1) / 2 + 1) :=
            mul_lt_mul_of_pos_left hexp_gt1 hpos_e
        _ = M m := rfl
    have hM_mem : M m ∈ Ioi (Real.iteratedExp k 0) :=
      lt_of_le_of_lt (Real.iteratedExp_le_of_le hkN 0) hM_gt_N
    have hdiv_ge : M m ≤ η / r := by
      rw [le_div_iff₀ hr.1]
      have hr_le : r ≤ R * Real.exp (-((m : ℝ) + 1) / 2 - 1) := hr.2.le
      calc M m * r
          ≤ M m * (R * Real.exp (-((m : ℝ) + 1) / 2 - 1)) :=
            mul_le_mul_of_nonneg_left hr_le (le_trans (Real.iteratedExp_pos hN1 0).le hM_gt_N.le)
        _ = (Real.iteratedExp N 0 * R) *
              (Real.exp (((m : ℝ) + 1) / 2 + 1) * Real.exp (-((m : ℝ) + 1) / 2 - 1)) := by
            dsimp [M]; ring
        _ = Real.iteratedExp N 0 * R := by
            rw [← Real.exp_add]
            have h0 : ((m : ℝ) + 1) / 2 + 1 + (-((m : ℝ) + 1) / 2 - 1) = 0 := by ring
            rw [h0, Real.exp_zero, mul_one]
        _ ≤ η := hη
    have hdiv_mem : η / r ∈ Ioi (Real.iteratedExp k 0) :=
      lt_of_lt_of_le hM_mem hdiv_ge
    have hp_pos : 0 < Real.iteratedLogProduct k (M m) :=
      Real.iteratedLogProduct_pos k hM_mem
    have hp_le : Real.iteratedLogProduct k (M m) ≤ Real.iteratedLogProduct k (η / r) :=
      (Real.strictMonoOn_iteratedLogProduct hk1).monotoneOn hM_mem hdiv_mem hdiv_ge
    have hprod_eq : ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / r))⁻¹ ^ 2 =
        ((Real.iteratedLogProduct k (η / r))⁻¹) ^ 2 := by
      rw [Finset.prod_pow, Finset.prod_inv_distrib, ← Real.iteratedLogProduct_def]
    rw [hprod_eq]
    gcongr
    exact inv_nonneg.mpr (le_trans hp_pos.le hp_le)

/-- Vanishing of both normalized logarithmic remainder quotients of `optTestFun n γ R j ℓ m` as
$m \to \infty$ whenever $\frac{(n + \gamma - 4)^2}{4} + \lambda_j > 0$. -/
theorem tendsto_optTestFun_logRemainder_quotients {n N : ℕ} (hn : 2 ≤ n) {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) (γ : ℝ) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j))
    (hden : 0 < ((n : ℝ) + γ - 4) ^ 2 / 4 + sphericalHarmonicEigenvalue n j) :
    Tendsto (fun m : ℕ ↦
      ((1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            gradNormSq (optTestFun n γ R j ℓ m) x) +
      (1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 4) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            sphereGradNormSq n (optTestFun n γ R j ℓ m) x)) /
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j ℓ m) x))
      atTop (𝓝 0) := by
  let f := optRadialProfile ((4 - γ - (n : ℝ)) / 2) R
  let D : ℕ → ℝ := fun m ↦ ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) * ‖f m r‖ ^ 2
  let N1 : ℕ → ℝ := fun m ↦ ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) * ‖deriv (f m) r‖ ^ 2
  have hD_pos : ∀ m : ℕ, 0 < D m := fun m ↦ optRadialProfile_pos_norm_sq_integral hR n γ m
  have hq1 : Tendsto (fun m : ℕ ↦ N1 m / D m) atTop (𝓝 ((4 - γ - (n : ℝ)) ^ 2 / 4)) :=
    tendsto_optRadialProfile_first_quotient hR n γ
  set lam : ℝ := sphericalHarmonicEigenvalue n j
  set d : ℝ := (n : ℝ)
  have hden_q : Tendsto (fun m : ℕ ↦
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j ℓ m) x) / D m)
      atTop (𝓝 ((d + γ - 4) ^ 2 / 4 + lam)) := by
    have heq : (fun m : ℕ ↦
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j ℓ m) x) / D m) =
        fun m : ℕ ↦ N1 m / D m + lam := by
      ext m
      rw [ball_gradNormSq_weight_optTestFun hn γ hR j ℓ m]
      change (N1 m + lam * D m) / D m = _
      have hDm := (hD_pos m).ne'
      field_simp [hDm]
    rw [heq]
    have hlim_eq : (4 - γ - d) ^ 2 / 4 + lam = (d + γ - 4) ^ 2 / 4 + lam := by ring
    rw [← hlim_eq]
    exact hq1.add tendsto_const_nhds
  obtain ⟨B, hB_nn, hB_lim, hB_bound⟩ := tendsto_iteratedLogRecipSqSum_bound N hη
  have hrem_bound : ∀ m : ℕ,
      0 ≤ ((1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            gradNormSq (optTestFun n γ R j ℓ m) x) +
      (1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 4) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            sphereGradNormSq n (optTestFun n γ R j ℓ m) x)) ∧
      ((1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            gradNormSq (optTestFun n γ R j ℓ m) x) +
      (1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 4) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            sphereGradNormSq n (optTestFun n γ R j ℓ m) x)) ≤
      (1 / 2 : ℝ) * B m *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j ℓ m) x) := by
    intro m
    let g_m := optTestFun n γ R j ℓ m
    have hg_cd := contDiff_optTestFun n γ hR j ℓ m
    obtain ⟨hg_supp, hg_ts⟩ := hasCompactSupport_and_tsupport_optTestFun n γ hR j ℓ m
    set hi_m : ℝ := R * Real.exp (-((m : ℝ) + 1) / 2 - 1)
    have hhi_pos : 0 < hi_m := mul_pos hR (Real.exp_pos _)
    have hgt_zero : ∀ y : EuclideanSpace ℝ (Fin n), hi_m < ‖y‖ →
        g_m y = 0 ∧ fderiv ℝ g_m y = 0 := by
      intro y hy
      have hev : g_m =ᶠ[𝓝 y] 0 := by
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | hi_m < ‖z‖} :=
          isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds hy] with z hz
        dsimp only [g_m]
        rw [optTestFun_def]
        have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (lt_trans hhi_pos hz).ne'
        rw [ite_eq_right_iff.mpr fun h ↦ (hz_ne h).elim,
          optRadialProfile_eq_zero_of_ge_hi hR m hz.le]
        simp
      exact ⟨hev.eq_of_nhds, by simpa using hev.fderiv_eq⟩
    have hgm_zero : ∀ x : EuclideanSpace ℝ (Fin n), hi_m ≤ ‖x‖ →
        g_m x = 0 ∧ gradNormSq g_m x = 0 ∧ sphereGradNormSq n g_m x = 0 := by
      intro x hx
      have hxn : 0 < ‖x‖ := lt_of_lt_of_le hhi_pos hx
      have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hxn.ne'
      let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (1 + 1 / ((k : ℝ) + 1)) • x
      have hseq_gt : ∀ k : ℕ, hi_m < ‖seq k‖ := by
        intro k
        have hfac : 1 < 1 + 1 / ((k : ℝ) + 1) := by
          have : 0 < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        have hnorm_s : ‖seq k‖ = (1 + 1 / ((k : ℝ) + 1)) * ‖x‖ := by
          dsimp [seq]
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        rw [hnorm_s]
        exact lt_of_le_of_lt hx (lt_mul_of_one_lt_left hxn hfac)
      have hseq_lim : Tendsto seq atTop (𝓝 x) := by
        have hfac_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.add h0
        have hx_const : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
        simpa [seq] using hfac_lim.smul hx_const
      have hg0 : g_m x = 0 := tendsto_nhds_unique
        (hg_cd.continuous.continuousAt.tendsto.comp hseq_lim)
        (tendsto_const_nhds.congr'
          (Filter.Eventually.of_forall fun k ↦ (hgt_zero _ (hseq_gt k)).1.symm))
      have hfd0 : fderiv ℝ g_m x = 0 := tendsto_nhds_unique
        ((hg_cd.continuous_fderiv (by simp)).continuousAt.tendsto.comp hseq_lim)
        (tendsto_const_nhds.congr'
          (Filter.Eventually.of_forall fun k ↦ (hgt_zero _ (hseq_gt k)).2.symm))
      have hgrad0 : gradNormSq g_m x = 0 := by simp [gradNormSq_def, hfd0]
      have hsph0 : sphereGradNormSq n g_m x = 0 := by
        let θx : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
          ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩
        have hx_eq : ‖x‖ • (θx : EuclideanSpace ℝ (Fin n)) = x := smul_inv_smul₀ hxn.ne' x
        have hgs := gradNormSq_smul_eq hn hxn θx
          ((hg_cd.of_le (by simp)).differentiable one_ne_zero _)
        rw [hx_eq, hgrad0] at hgs
        have hnn1 : 0 ≤ ‖deriv (fun t : ℝ ↦ g_m (t • (θx : EuclideanSpace ℝ (Fin n)))) ‖x‖‖ ^ 2 :=
          sq_nonneg _
        have hnn2 : 0 ≤ ‖x‖⁻¹ ^ 2 * sphereGradNormSq n g_m x :=
          mul_nonneg (sq_nonneg _) (sphereGradNormSq_nonneg n g_m x)
        have hinv_pos : 0 < ‖x‖⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hxn)
        have hmul0 : ‖x‖⁻¹ ^ 2 * sphereGradNormSq n g_m x = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left hinv_pos.ne'
      exact ⟨hg0, hgrad0, hsph0⟩
    have hpt_rad : ∀ x : EuclideanSpace ℝ (Fin n),
        ‖x‖ ^ (γ - 4) * sphereGradNormSq n g_m x ≤ ‖x‖ ^ (γ - 2) * gradNormSq g_m x := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [sphereGradNormSq_def]
        simp only [norm_zero, ne_eq, not_true_eq_false, and_false, ↓reduceDIte, mul_zero]
        exact mul_nonneg (Real.rpow_nonneg le_rfl _) (gradNormSq_nonneg g_m 0)
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let θx : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
          ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩
        have hx_eq : ‖x‖ • (θx : EuclideanSpace ℝ (Fin n)) = x := smul_inv_smul₀ hxn.ne' x
        have hgs := gradNormSq_smul_eq hn hxn θx
          ((hg_cd.of_le (by simp)).differentiable one_ne_zero _)
        rw [hx_eq] at hgs
        have hsph_le : ‖x‖⁻¹ ^ 2 * sphereGradNormSq n g_m x ≤ gradNormSq g_m x := by
          linarith [sq_nonneg ‖deriv (fun t : ℝ ↦ g_m (t • (θx : EuclideanSpace ℝ (Fin n)))) ‖x‖‖]
        have hpow_rel : ‖x‖ ^ (γ - 4) = ‖x‖ ^ (γ - 2) * ‖x‖⁻¹ ^ 2 := by
          rw [← Real.rpow_natCast ‖x‖⁻¹ 2, Real.inv_rpow hxn.le, ← Real.rpow_neg hxn.le,
            ← Real.rpow_add hxn]
          congr 1; ring
        rw [hpow_rel, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsph_le (Real.rpow_nonneg hxn.le _)
    have hpt1 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          gradNormSq g_m x ≤
        B m * (‖x‖ ^ (γ - 2) * gradNormSq g_m x) := by
      intro x hx
      by_cases hx_hi : hi_m ≤ ‖x‖
      · conv_lhs => rw [(hgm_zero x hx_hi).2.1, mul_zero]
        exact mul_nonneg (hB_nn m)
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (gradNormSq_nonneg g_m x))
      · rcases eq_or_ne x 0 with rfl | hx0
        · have hev0 : g_m =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] 0 :=
            notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ (hg_ts hm).2 rfl
          have hfd0 : fderiv ℝ g_m 0 = 0 := by simpa using hev0.fderiv_eq
          have hg0 : gradNormSq g_m 0 = 0 := by simp [gradNormSq_def, hfd0]
          conv_lhs => rw [hg0, mul_zero]
          exact mul_nonneg (hB_nn m)
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (gradNormSq_nonneg g_m 0))
        · have hx_mem : ‖x‖ ∈ Ioo (0 : ℝ) hi_m := ⟨norm_pos_iff.mpr hx0, lt_of_not_ge hx_hi⟩
          have hq_le : (∑ k ∈ Finset.Icc 1 N,
              ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) ≤ B m := by
            rw [← iteratedLogRecipSqSum_eq_sum_prod]
            exact hB_bound m ‖x‖ hx_mem
          have hnn_f : 0 ≤ ‖x‖ ^ (γ - 2) * gradNormSq g_m x :=
            mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (gradNormSq_nonneg g_m x)
          calc ‖x‖ ^ (γ - 2) *
                (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
                gradNormSq g_m x
              = (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
                  (‖x‖ ^ (γ - 2) * gradNormSq g_m x) := by ring
            _ ≤ B m * (‖x‖ ^ (γ - 2) * gradNormSq g_m x) :=
                mul_le_mul_of_nonneg_right hq_le hnn_f
    have hpt2 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 4) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          sphereGradNormSq n g_m x ≤
        B m * (‖x‖ ^ (γ - 2) * gradNormSq g_m x) := by
      intro x _
      by_cases hx_hi : hi_m ≤ ‖x‖
      · conv_lhs => rw [(hgm_zero x hx_hi).2.2, mul_zero]
        exact mul_nonneg (hB_nn m)
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (gradNormSq_nonneg g_m x))
      · rcases eq_or_ne x 0 with rfl | hx0
        · rw [sphereGradNormSq_def]
          simp only [norm_zero, ne_eq, not_true_eq_false, and_false, ↓reduceDIte, mul_zero]
          exact mul_nonneg (hB_nn m)
            (mul_nonneg (Real.rpow_nonneg le_rfl _) (gradNormSq_nonneg g_m 0))
        · have hx_mem : ‖x‖ ∈ Ioo (0 : ℝ) hi_m := ⟨norm_pos_iff.mpr hx0, lt_of_not_ge hx_hi⟩
          have hq_le : (∑ k ∈ Finset.Icc 1 N,
              ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) ≤ B m := by
            rw [← iteratedLogRecipSqSum_eq_sum_prod]
            exact hB_bound m ‖x‖ hx_mem
          have hq_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N,
              ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2 := by
            rw [← iteratedLogRecipSqSum_eq_sum_prod]
            exact iteratedLogRecipSqSum_nonneg N η ‖x‖
          calc ‖x‖ ^ (γ - 4) *
                (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
                sphereGradNormSq n g_m x
              = (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
                  (‖x‖ ^ (γ - 4) * sphereGradNormSq n g_m x) := by ring
            _ ≤ B m * (‖x‖ ^ (γ - 2) * gradNormSq g_m x) :=
                mul_le_mul hq_le (hpt_rad x)
                  (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
                    (sphereGradNormSq_nonneg n g_m x))
                  (hB_nn m)
    have hnn1 : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          gradNormSq g_m x := by
      refine setIntegral_nonneg measurableSet_ball fun x _ ↦ ?_
      have hq_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N,
          ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2 := by
        rw [← iteratedLogRecipSqSum_eq_sum_prod]
        exact iteratedLogRecipSqSum_nonneg N η ‖x‖
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) hq_nn)
        (gradNormSq_nonneg g_m x)
    have hnn2 : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 4) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          sphereGradNormSq n g_m x := by
      refine setIntegral_nonneg measurableSet_ball fun x _ ↦ ?_
      have hq_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N,
          ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2 := by
        rw [← iteratedLogRecipSqSum_eq_sum_prod]
        exact iteratedLogRecipSqSum_nonneg N η ‖x‖
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) hq_nn)
        (sphereGradNormSq_nonneg n g_m x)
    have hgrad_supp : HasCompactSupport (gradNormSq g_m) := by
      refine (hg_supp.fderiv ℝ).mono' fun x hx ↦ ?_
      by_contra hnot
      apply hx
      have hfd0 : fderiv ℝ g_m x = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [gradNormSq_def, hfd0]
    have hgrad_ts : tsupport (gradNormSq g_m) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ) := by
      refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport g_m)).trans hg_ts
      by_contra hnot
      apply hx
      have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd0 : fderiv ℝ g_m x = 0 := by simpa using hev.fderiv_eq
      simp [gradNormSq_def, hfd0]
    have hc_grad_gm : Continuous (gradNormSq g_m) := by
      have hfun : gradNormSq g_m = fun y ↦ ∑ i ∈ Finset.univ,
          ‖fderiv ℝ g_m y (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)‖ ^ 2 :=
        funext fun y ↦ gradNormSq_def g_m y
      rw [hfun]
      have hsum_cont : ∀ S : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))),
          Continuous (fun y ↦ ∑ i ∈ S,
            ‖fderiv ℝ g_m y (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i)‖ ^ 2) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp_rw [Finset.sum_empty]; exact continuous_const
        | @insert i s hi ih =>
          simp_rw [Finset.sum_insert hi]
          exact (((hg_cd.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
            continuous_const).norm.pow 2 |>.add ih
      exact hsum_cont Finset.univ
    have hi_rhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        B m * (‖x‖ ^ (γ - 2) * gradNormSq g_m x))
        (Metric.ball 0 R) volume :=
      (integrableOn_ball_weight_mul_of_tsupport hR
        ((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
          fun _ hr ↦ Or.inl hr.1.ne')
        hc_grad_gm hgrad_supp hgrad_ts).const_mul (B m)
    have hi_lhs1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖x‖ ^ (γ - 2) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          gradNormSq g_m x) (Metric.ball 0 R) volume := by
      have heq_f : (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖x‖ ^ (γ - 2) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            gradNormSq g_m x) =
          fun x ↦ (‖x‖ ^ (γ - 2) * iteratedLogRecipSqSum N η ‖x‖) * gradNormSq g_m x := by
        ext x; rw [iteratedLogRecipSqSum_eq_sum_prod]
      rw [heq_f]
      exact integrableOn_ball_weight_mul_of_tsupport hR
        (((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
          fun _ hr ↦ Or.inl hr.1.ne').mul
          (continuousOn_iteratedLogRecipSqSum hR hη))
        hc_grad_gm hgrad_supp hgrad_ts
    have hint1 : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          gradNormSq g_m x) ≤
        B m * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) * gradNormSq g_m x) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hi_lhs1 hi_rhs measurableSet_ball hpt1
    have hint2 : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 4) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          sphereGradNormSq n g_m x) ≤
        B m * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) * gradNormSq g_m x) := by
      by_cases hInt2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖x‖ ^ (γ - 4) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            sphereGradNormSq n g_m x) (Metric.ball 0 R) volume
      · rw [← integral_const_mul]
        exact setIntegral_mono_on hInt2 hi_rhs measurableSet_ball hpt2
      · rw [integral_undef hInt2]
        exact mul_nonneg (hB_nn m) (setIntegral_nonneg measurableSet_ball fun x _ ↦
          mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (gradNormSq_nonneg g_m x))
    refine ⟨by linarith, ?_⟩
    linarith
  have hev_den_pos : ∀ᶠ m : ℕ in atTop,
      0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j ℓ m) x := by
    have hev_q := (tendsto_order.mp hden_q).1 0 hden
    filter_upwards [hev_q] with m hm
    have hq_eq : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j ℓ m) x) =
        ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j ℓ m) x) / D m) * D m :=
      (div_mul_cancel₀ _ (hD_pos m).ne').symm
    rw [hq_eq]
    exact mul_pos hm (hD_pos m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by convert hB_lim.const_mul (1 / 2 : ℝ) using 1; norm_num) ?_ ?_
  · filter_upwards [hev_den_pos] with m hm
    exact div_nonneg (hrem_bound m).1 hm.le
  · filter_upwards [hev_den_pos] with m hm
    rw [div_le_iff₀ hm]
    exact (hrem_bound m).2

end Limits

section Optimality

/-- Optimality of $A_{n,\gamma}$ in the logarithmic power-weighted Hardy--Rellich inequality
`(2.7a)`: excluding the two cases $(\alpha)$ $n = 2, \gamma = 2$ and $(\beta)$ $n = 3, \gamma = 1$,
for every $C > A_{n,\gamma}$ and every scalar field $\mathbb{K}$ (`[RCLike 𝕜]`), there exists a
smooth compactly supported test function $f \in C_0^\infty(B_n(0; R) \setminus \{0\}; \mathbb{K})$
with strictly positive weighted gradient norm integral for which `(2.7a)` fails when
$A_{n,\gamma}$ is replaced by $C$. -/
theorem hardyRellichConst_optimal {n N : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {R η : ℝ} (hR : 0 < R) (hη : Real.iteratedExp N 0 * R ≤ η) (γ : ℝ)
    (h22 : ¬(n = 2 ∧ γ = 2)) (h31 : ¬(n = 3 ∧ γ = 1))
    {C : ℝ} (hC : hardyRellichConst n γ < C) :
    ∃ f : EuclideanSpace ℝ (Fin n) → 𝕜,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ) ∧
      0 < (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq f x) ∧
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ γ * ‖-(Δ f x)‖ ^ 2) <
      C * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq f x) +
      (1 / 4 : ℝ) * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          gradNormSq f x) +
      (1 / 4 : ℝ) * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 4) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          sphereGradNormSq n f x) := by
  obtain ⟨j₀, hj₀, -⟩ := exists_min_hardyRellichModeCoeff hn γ
  have hden := four_inv_sub_add_eigen_pos_of_ne hn γ h22 h31 hj₀
  let ℓ₀ : Fin (sphericalHarmonicMultiplicity n j₀) :=
    ⟨0, sphericalHarmonicMultiplicity_pos hn j₀⟩
  have hray := tendsto_optTestFun_rayleighQuotient hn γ hR j₀ ℓ₀ hden
  have hrem := tendsto_optTestFun_logRemainder_quotients hn hR hη γ j₀ ℓ₀ hden
  rw [← hj₀] at hray
  have hdiff := hray.sub hrem
  rw [sub_zero] at hdiff
  let D : ℕ → ℝ := fun m ↦ ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) *
    ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m r‖ ^ 2
  have hD_pos : ∀ m : ℕ, 0 < D m := fun m ↦ optRadialProfile_pos_norm_sq_integral hR n γ m
  have hden_q : Tendsto (fun m : ℕ ↦
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j₀ ℓ₀ m) x) / D m)
      atTop (𝓝 (((n : ℝ) + γ - 4) ^ 2 / 4 + sphericalHarmonicEigenvalue n j₀)) := by
    have heq : (fun m : ℕ ↦
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j₀ ℓ₀ m) x) / D m) =
        fun m : ℕ ↦
          (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) *
            ‖deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) R m) r‖ ^ 2) / D m +
          sphericalHarmonicEigenvalue n j₀ := by
      ext m
      rw [ball_gradNormSq_weight_optTestFun hn γ hR j₀ ℓ₀ m]
      have hDm := (hD_pos m).ne'
      change (_ + sphericalHarmonicEigenvalue n j₀ * D m) / D m = _
      rw [add_div, mul_div_cancel_right₀ _ hDm]
    rw [heq]
    have hlim_eq : (4 - γ - (n : ℝ)) ^ 2 / 4 + sphericalHarmonicEigenvalue n j₀ =
        ((n : ℝ) + γ - 4) ^ 2 / 4 + sphericalHarmonicEigenvalue n j₀ := by ring
    rw [← hlim_eq]
    exact (tendsto_optRadialProfile_first_quotient hR n γ).add tendsto_const_nhds
  have hev_den_pos : ∀ᶠ m : ℕ in atTop,
      0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j₀ ℓ₀ m) x := by
    have hev_q := (tendsto_order.mp hden_q).1 0 hden
    filter_upwards [hev_q] with m hm
    have hq_eq : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j₀ ℓ₀ m) x) =
        ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) * gradNormSq (optTestFun n γ R j₀ ℓ₀ m) x) / D m) * D m :=
      (div_mul_cancel₀ _ (hD_pos m).ne').symm
    rw [hq_eq]
    exact mul_pos hm (hD_pos m)
  obtain ⟨m, hm_lt, hm_pos⟩ := ((tendsto_order.mp hdiff).2 C hC |>.and hev_den_pos).exists
  let g := optTestFun n γ R j₀ ℓ₀ m
  let f : EuclideanSpace ℝ (Fin n) → 𝕜 := fun x ↦ RCLike.ofReal (g x)
  have hg_cd : ContDiff ℝ ∞ g := contDiff_optTestFun n γ hR j₀ ℓ₀ m
  obtain ⟨hg_supp, hg_ts⟩ := hasCompactSupport_and_tsupport_optTestFun n γ hR j₀ ℓ₀ m
  have hf_cd : ContDiff ℝ ∞ f :=
    (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp hg_cd
  have hf_supp : HasCompactSupport f :=
    hg_supp.comp_left (g := (RCLike.ofReal : ℝ → 𝕜)) (map_zero _)
  have hf_ts : tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ) :=
    (tsupport_comp_subset (RCLike.ofReal_zero (K := 𝕜)) g).trans hg_ts
  have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin n), gradNormSq f x = gradNormSq g x := by
    intro x
    rw [gradNormSq_eq_re_add_im ((hf_cd.of_le (by simp)).differentiable one_ne_zero x),
      gradNormSq_real]
    have hre : (fun y ↦ RCLike.re (f y)) = g := funext fun y ↦ by simp [f]
    have him : (fun y ↦ RCLike.im (f y)) = Function.const _ (0 : ℝ) :=
      funext fun y ↦ by simp [f]
    rw [hre, him, gradient_const, norm_zero, zero_pow two_ne_zero, add_zero]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hsph_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      sphereGradNormSq n f x = sphereGradNormSq n g x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [sphereGradNormSq_def]
    · rw [sphereGradNormSq_eq_re_add_im hn f hx0, sphereGradNormSq_real hn g hx0]
      have hre : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          RCLike.re (f (‖x‖ • (q : EuclideanSpace ℝ (Fin n))))) =
          fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            g (‖x‖ • (q : EuclideanSpace ℝ (Fin n))) := funext fun _ ↦ by simp [f]
      have him : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          RCLike.im (f (‖x‖ • (q : EuclideanSpace ℝ (Fin n))))) =
          fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp [f]
      rw [hre, him, TauCeti.Manifold.mgradient_const, Pi.zero_apply, norm_zero,
        zero_pow two_ne_zero, add_zero]
  have hlap_eq : ∀ x : EuclideanSpace ℝ (Fin n), ‖-(Δ f x)‖ ^ 2 = ‖-(Δ g x)‖ ^ 2 := by
    intro x
    have hf_comp : f = (RCLike.ofRealCLM (K := 𝕜)) ∘ g := rfl
    have hΔ : Δ f x = RCLike.ofReal (Δ g x) := by
      rw [hf_comp, ((hg_cd.of_le (by simp)).contDiffAt).laplacian_CLM_comp_left]
      rfl
    rw [hΔ, ← map_neg, RCLike.norm_ofReal, Real.norm_eq_abs, sq_abs]
  refine ⟨f, hf_cd, hf_supp, hf_ts, ?_, ?_⟩
  · simpa only [hgrad_eq] using hm_pos
  · simp_rw [hgrad_eq, hsph_eq, hlap_eq]
    rw [div_sub_div_same, div_lt_iff₀ hm_pos] at hm_lt
    linarith

/-- Test-function specialization of `hardyRellichConst_optimal` on
$\mathcal{D}(B_n(0; R) \setminus \{0\}; \mathbb{K})$. -/
theorem hardyRellichConst_optimal_testFunction {n N : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {R η : ℝ} (hR : 0 < R) (hη : Real.iteratedExp N 0 * R ≤ η) (γ : ℝ)
    (h22 : ¬(n = 2 ∧ γ = 2)) (h31 : ¬(n = 3 ∧ γ = 1))
    {C : ℝ} (hC : hardyRellichConst n γ < C) :
    ∃ f : 𝓓(⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ {0},
      isOpen_ball.sdiff isClosed_singleton⟩, 𝕜),
      0 < (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq f x) ∧
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ γ * ‖-(Δ (f : EuclideanSpace ℝ (Fin n) → 𝕜) x)‖ ^ 2) <
      C * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) * gradNormSq f x) +
      (1 / 4 : ℝ) * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 2) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          gradNormSq f x) +
      (1 / 4 : ℝ) * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 4) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          sphereGradNormSq n f x) := by
  obtain ⟨f, hf_cd, hf_supp, hf_ts, hpos, hlt⟩ :=
    hardyRellichConst_optimal (𝕜 := 𝕜) hn hR hη γ h22 h31 hC
  exact ⟨⟨f, hf_cd, hf_supp, hf_ts⟩, hpos, hlt⟩

end Optimality

end Papers.arxiv_2407_05212
