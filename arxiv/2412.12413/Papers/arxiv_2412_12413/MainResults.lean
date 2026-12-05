module

public import PaperLib.LinearAlgebra.QuantumInformation.SubspaceSuboptimality
public import PaperLib.Probability.RandomMatrix.RealGaussianSeries
public import Papers.arxiv_2412_12413.Concentration
public import Papers.arxiv_2412_12413.Defs
public import Papers.arxiv_2412_12413.Interpolation
public import Papers.arxiv_2412_12413.Randomization
public import Papers.arxiv_2412_12413.Reduction
public import Papers.arxiv_2412_12413.VarianceBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Senen-Cerda, "The suboptimality
   ratio of projective measurements restricted to low-rank subspaces", arXiv:2412.12413 (v1),
   https://arxiv.org/abs/2412.12413v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Main Suboptimality Bound, Procrustes Approximation Inequality, and Non-Vacuity Witness

Final synthesis combining the reduction to weighted projective measurements (`Reduction.lean`),
frame equipartition variance bounds (`VarianceBound.lean`), Gaussian randomization
(`Randomization.lean`), matrix Gaussian concentration (`Concentration.lean`), and complex
interpolation fourth-power extraction (`Interpolation.lean`) to prove the main theorems of Albert
Senen-Cerda, *"The suboptimality ratio of projective measurements restricted to low-rank
subspaces"*, `arXiv:2412.12413v1` in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2412_12413.suboptimalityLogConst`: explicit universal polylogarithmic factor
  $3 (16 + 32 / (\log 2)^2) \cdot 64^2 > 0$.
- `Papers.arxiv_2412_12413.re_trace_mul_pmChannel_le_subspacePMOpt_mul_log_pow_four_of_large`,
  `Papers.arxiv_2412_12413.re_trace_mul_pmChannel_le_subspacePMOpt_mul_log_pow_four`:
  large-$n$ and general-$n$ upper bounds
  $\mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{P}[\rho]) \le c\,(\log r)^4\,
  \mathrm{subspacePMOpt}(H, \mathcal{S}, \rho, \tau)$ (Section 4.6).
- `Papers.arxiv_2412_12413.ambientPMOpt_le_log_pow_four_mul_subspacePMOpt`,
  `Papers.arxiv_2412_12413.main_suboptimality_bound`,
  `Papers.arxiv_2412_12413.subspaceSuboptimalityRatio_le_const_mul_log_pow_four`,
  `Papers.arxiv_2412_12413.subspaceSuboptimalityRatio_le_log_pow_four`:
  main polylogarithmic suboptimality theorems $K_{n, r} \le c\,(\log r)^4$ for all $n \ge r \ge 2$
  (Section 1, Eq. `\eqref{thm:intro_main}` and Section 3, Theorem `\ref{thm:main}`).
- `Papers.arxiv_2412_12413.cor_approximation_inequality_explicit`,
  `Papers.arxiv_2412_12413.cor_approximation_inequality`,
  `Papers.arxiv_2412_12413.cor_approximation_inequality_opt`:
  repaired Procrustes approximation inequality for $r \ge 2$
  (Section 3, Corollary `\ref{cor:approximation_inequality}`).
- `Papers.arxiv_2412_12413.ambientPMOpt_le_of_suboptimalityConjecture`,
  `Papers.arxiv_2412_12413.procrustes_approximation_of_suboptimalityConjecture`:
  conditional consequences of `QuantumInformation.SubspacePMSuboptimalityConjecture`
  (Section 5, Conjecture `\ref{conj:C_is_one}`).
- `Papers.arxiv_2412_12413.exists_suboptimality_main_witness`: explicit concrete non-vacuity
  witness on $\mathbb{C}^4$ with $2$-dimensional subspace ($r = 2$, $\rho \ne \tau$).

## Source correspondence

- Source LaTeX (`arXiv:2412.12413v1`),
  `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex`:
  - Section 1 and Section 3 (`Theorem~\ref{thm:main}`):
    `subspaceSuboptimalityRatio_le_log_pow_four`, `main_suboptimality_bound`,
    `ambientPMOpt_le_log_pow_four_mul_subspacePMOpt`.
  - Section 3 (`Corollary~\ref{cor:approximation_inequality}`,
    Eq. `\eqref{eqn:approximation_inequality}`): `cor_approximation_inequality`,
    `cor_approximation_inequality_opt`.
  - Section 4.6 (`\label{sec:final_steps}`, Eqs. `\eqref{eqn:proof_upper_bound_1}`--
    `\eqref{eqn:proof_upper_bound_7}`):
    `re_trace_mul_pmChannel_le_subspacePMOpt_mul_log_pow_four_of_large`,
    `re_trace_mul_pmChannel_le_subspacePMOpt_mul_log_pow_four`.
  - Section 5 (`Conjecture~\ref{conj:C_is_one}`): `ambientPMOpt_le_of_suboptimalityConjecture`,
    `procrustes_approximation_of_suboptimalityConjecture`.

## Formalization Notes

- In Corollary `\ref{cor:approximation_inequality}` (Section 3, Eq.
  `\eqref{eqn:approximation_inequality}`) of `arXiv:2412.12413v1`, the condition $r \ge 2$ from
  Theorem `\ref{thm:main}` is omitted; `Errata.lean` (`erratum_cor_approximation_inequality_r_one`)
  exhibits a counterexample at $r = 1$. Both `cor_approximation_inequality` and
  `cor_approximation_inequality_opt` include the sharp hypothesis $2 \le \dim \mathcal{S}$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Module ProbabilityTheory QuantumInformation
open scoped BigOperators ComplexOrder InnerProductSpace

namespace Papers.arxiv_2412_12413

/-! ### Universal Polylogarithmic Constant and Large-$n$ Combining Argument -/

section LargeNCombining

/-- Explicit universal polylogarithmic constant $c = 3 (16 + 32 / (\log 2)^2) \cdot 64^2 > 0$. -/
def suboptimalityLogConst : ℝ :=
  3 * ((16 + 32 / (Real.log 2) ^ 2) * (64 : ℝ) ^ 2)

theorem suboptimalityLogConst_def :
    suboptimalityLogConst = 3 * ((16 + 32 / (Real.log 2) ^ 2) * (64 : ℝ) ^ 2) := rfl

theorem suboptimalityLogConst_pos : 0 < suboptimalityLogConst := by
  rw [suboptimalityLogConst_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

private lemma max_sixty_four_inv_log_two : max (64 : ℝ) (1 / Real.log 2) = 64 := by
  refine max_eq_left ?_
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma pmChannel_finsetSum {S ι κ : Type*} [AddCommMonoid S] [Module ℂ S] [Fintype ι]
    (Q : ι → (S →ₗ[ℂ] S)) (s : Finset κ) (f : κ → (S →ₗ[ℂ] S)) :
    pmChannel Q (∑ k ∈ s, f k) = ∑ k ∈ s, pmChannel Q (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, pmChannel_add, ih, Finset.sum_insert ha]

private lemma continuous_re_trace_weightedPM_gaussianWeightOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {r T : ℕ}
    (σ τ : S →ₗ[ℂ] S) (Q : Fin r → (S →ₗ[ℂ] S)) (L : Fin T → (S →ₗ[ℂ] S)) :
    Continuous fun g : Fin T → ℝ ↦
      (LinearMap.trace ℂ S
        (σ * (gaussianWeightOp L g *
          pmChannel Q (LinearMap.adjoint (gaussianWeightOp L g) * τ * gaussianWeightOp L g) *
          LinearMap.adjoint (gaussianWeightOp L g)))).re := by
  have hadj (g : Fin T → ℝ) :
      LinearMap.adjoint (gaussianWeightOp L g) =
        ∑ t : Fin T, (g t : ℂ) • LinearMap.adjoint (L t) := by
    rw [gaussianWeightOp_def, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smulₛₗ LinearMap.adjoint (g t : ℂ) (L t), Complex.conj_ofReal]
  have hexp (g : Fin T → ℝ) :
      (LinearMap.trace ℂ S
        (σ * (gaussianWeightOp L g *
          pmChannel Q (LinearMap.adjoint (gaussianWeightOp L g) * τ * gaussianWeightOp L g) *
          LinearMap.adjoint (gaussianWeightOp L g)))).re =
        ∑ t₁ : Fin T, ∑ t₄ : Fin T, ∑ t₂ : Fin T, ∑ t₃ : Fin T,
          (g t₃ * g t₂ * g t₄ * g t₁) *
            (LinearMap.trace ℂ S
              (σ * (L t₃ * pmChannel Q (LinearMap.adjoint (L t₂) * τ * L t₄) *
                LinearMap.adjoint (L t₁)))).re := by
    rw [hadj g, gaussianWeightOp_def]
    simp only [Finset.sum_mul, Finset.mul_sum, pmChannel_finsetSum, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₄ _ ↦
      Finset.sum_congr rfl fun t₂ _ ↦ Finset.sum_congr rfl fun t₃ _ ↦ ?_
    have hsmul :
        σ * ((g t₃ : ℂ) • L t₃ *
            pmChannel Q ((g t₂ : ℂ) • LinearMap.adjoint (L t₂) * τ * ((g t₄ : ℂ) • L t₄)) *
            ((g t₁ : ℂ) • LinearMap.adjoint (L t₁))) =
          ((g t₃ * g t₂ * g t₄ * g t₁ : ℝ) : ℂ) •
            (σ * (L t₃ * pmChannel Q (LinearMap.adjoint (L t₂) * τ * L t₄) *
              LinearMap.adjoint (L t₁))) := by
      simp only [mul_smul_comm, smul_mul_assoc, pmChannel_smul, smul_smul, Complex.ofReal_mul]
      ring_nf
    rw [hsmul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp_rw [hexp]
  refine continuous_finsetSum Finset.univ fun t₁ _ ↦
    continuous_finsetSum Finset.univ fun t₄ _ ↦
    continuous_finsetSum Finset.univ fun t₂ _ ↦
    continuous_finsetSum Finset.univ fun t₃ _ ↦ ?_
  fun_prop

/-- Large-$n$ synthesis (Section 4.6, Eqs. `\eqref{eqn:proof_upper_bound_1}`--
`\eqref{eqn:proof_upper_bound_5}`): when $r = \dim \mathcal{S} \ge 2$ and
$T = \lceil n / r \rceil \ge T_0(r)$, every rank-one projective measurement $\mathcal{P}$ on $H$
satisfies $\mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{P}[\rho]) \le
\mathrm{suboptimalityLogConst} \cdot (\log r)^4 \,
\mathrm{subspacePMOpt}(H, \mathcal{S}, \rho, \tau)$. -/
theorem re_trace_mul_pmChannel_le_subspacePMOpt_mul_log_pow_four_of_large
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (S : Submodule ℂ H) (hr : 2 ≤ Module.finrank ℂ S) {ρ τ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ)
    (hlarge :
      let r := Module.finrank ℂ S
      let n := Module.finrank ℂ H
      let k := max 1 (Nat.floor (Real.log r))
      let T₀ := Nat.factorial k * k ^ (2 * k) * r ^ k + 1
      T₀ ≤ (n + r - 1) / r)
    {P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re ≤
      suboptimalityLogConst * (Real.log (Module.finrank ℂ S)) ^ 4 * subspacePMOpt H S ρ τ := by
  let r := Module.finrank ℂ S
  let n := Module.finrank ℂ H
  let T := (n + r - 1) / r
  have hr1 : 1 ≤ r := by omega
  obtain ⟨e, v, hv, hred⟩ := reduction_to_weightedPM_frame S hr1 hρ.isPositive.isSymmetric
    hρ_supp hτ.isPositive.isSymmetric hτ_supp hP
  obtain ⟨π, Θ, hvar_lt⟩ :=
    exists_perm_phase_opNorm_equipartitionVarianceOp_lt_explicit r hr hlarge e hv
  let L : Fin T → (S →ₗ[ℂ] S) := fun t ↦ equipartitionWeightOp e v π Θ t
  let Q : Fin r → (S →ₗ[ℂ] S) := ofOrthonormalBasis e
  obtain ⟨hQ, hsum_tr, hsum_L⟩ := hred π Θ
  have hρS : IsDensityOperator (restrictSubmodule S ρ) :=
    isDensityOperator_restrictSubmodule S hρ hρ_supp
  have hτS : IsDensityOperator (restrictSubmodule S τ) :=
    isDensityOperator_restrictSubmodule S hτ hτ_supp
  have hsub_nn : 0 ≤ subspacePMOpt H S ρ τ :=
    subspacePMOpt_nonneg S hρ.isPositive hτ.isPositive
  have htr_comm : (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re =
      (LinearMap.trace ℂ H (ρ * pmChannel P τ)).re := by
    rw [trace_mul_pmChannel_comm]
  have hweighted_eq :
      (LinearMap.trace ℂ H (ρ * pmChannel P τ)).re =
        ∑ t : Fin T, (LinearMap.trace ℂ S (restrictSubmodule S ρ *
          (L t * pmChannel Q (LinearMap.adjoint (L t) * restrictSubmodule S τ * L t) *
            LinearMap.adjoint (L t)))).re := by
    rw [hsum_tr]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [weightedPM_eq_comp_pmChannel]
  have hrand := sum_re_trace_weightedPM_le_three_mul_expectation
    hρS.isPositive hτS.isPositive hQ L
  let Φ : (Fin T → ℝ) → ℝ := fun g ↦
    (LinearMap.trace ℂ S (restrictSubmodule S ρ * (gaussianWeightOp L g *
      pmChannel Q (LinearMap.adjoint (gaussianWeightOp L g) * restrictSubmodule S τ *
        gaussianWeightOp L g) *
      LinearMap.adjoint (gaussianWeightOp L g)))).re
  have hrand' :
      (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re ≤
        3 * ∫ g : Fin T → ℝ, Φ g ∂realGaussianSeriesMeasure (Fin T) := by
    rw [htr_comm, hweighted_eq]
    exact hrand
  have hΦ_pt : ∀ g : Fin T → ℝ,
      Φ g ≤ ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ^ 4 * subspacePMOpt H S ρ τ := fun g ↦ by
    obtain ⟨Z, hZ, hle⟩ := exists_pm_re_trace_weightedPM_le hρS hτS (gaussianWeightOp L g) hQ
    have hZ_le : (LinearMap.trace ℂ S
        (restrictSubmodule S ρ * pmChannel Z (restrictSubmodule S τ))).re ≤
        subspacePMOpt H S ρ τ := by
      rw [trace_mul_pmChannel_comm]
      exact re_trace_mul_pmChannel_le_subspacePMOpt S hZ ρ τ
    exact hle.trans (mul_le_mul_of_nonneg_left hZ_le (pow_nonneg (norm_nonneg _) 4))
  have hΦ_nn : ∀ g : Fin T → ℝ, 0 ≤ Φ g := fun g ↦ by
    dsimp only [Φ]
    rw [← weightedPM_eq_comp_pmChannel]
    exact re_trace_mul_weightedPM_nonneg hQ (gaussianWeightOp L g) hρS.isPositive hτS.isPositive
  have hΦ_cont : Continuous Φ :=
    continuous_re_trace_weightedPM_gaussianWeightOp (restrictSubmodule S ρ)
      (restrictSubmodule S τ) Q L
  have hint_norm : Integrable (fun g : Fin T → ℝ ↦
      ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ^ 4 * subspacePMOpt H S ρ τ)
      (realGaussianSeriesMeasure (Fin T)) :=
    (integrable_opNorm_pow_four_gaussianWeightOp L).mul_const (subspacePMOpt H S ρ τ)
  have hΦ_int : Integrable Φ (realGaussianSeriesMeasure (Fin T)) := by
    refine hint_norm.mono' hΦ_cont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_of_nonneg (hΦ_nn g)]
    exact hΦ_pt g
  have hint_mono :
      ∫ g : Fin T → ℝ, Φ g ∂realGaussianSeriesMeasure (Fin T) ≤
        (∫ g : Fin T → ℝ, ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ^ 4
          ∂realGaussianSeriesMeasure (Fin T)) * subspacePMOpt H S ρ τ := by
    refine (integral_mono hΦ_int hint_norm hΦ_pt).trans_eq ?_
    exact integral_mul_const _ _
  have hvar_op :
      ‖(∑ t : Fin T, LinearMap.adjoint (L t) * L t).toContinuousLinearMap‖ ≤
        (64 : ℝ) * Real.log r := by
    simpa only [equipartitionVarianceOp_def, equipartitionGramBlock_def, L] using hvar_lt.le
  have hconc := integral_opNorm_pow_four_gaussianWeightOp_le hr hsum_L
    (by norm_num : (0 : ℝ) ≤ 64) hvar_op
  rw [max_sixty_four_inv_log_two] at hconc
  calc (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re
      ≤ 3 * ∫ g : Fin T → ℝ, Φ g ∂realGaussianSeriesMeasure (Fin T) := hrand'
    _ ≤ 3 * ((∫ g : Fin T → ℝ, ‖(gaussianWeightOp L g).toContinuousLinearMap‖ ^ 4
          ∂realGaussianSeriesMeasure (Fin T)) * subspacePMOpt H S ρ τ) :=
        mul_le_mul_of_nonneg_left hint_mono (by norm_num)
    _ ≤ 3 * (((16 + 32 / (Real.log 2) ^ 2) * (64 : ℝ) ^ 2 * (Real.log r) ^ 4) *
          subspacePMOpt H S ρ τ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hconc hsub_nn) (by norm_num)
    _ = suboptimalityLogConst * (Real.log r) ^ 4 * subspacePMOpt H S ρ τ := by
        rw [suboptimalityLogConst_def]
        ring

end LargeNCombining

/-! ### Small-$n$ Enlargement and Main Theorems (Section 4.6, Section 3, Corollary 1) -/

section SmallNAndMainTheorems

private def embedEuclidean {n N : ℕ} (hle : n ≤ N) :
    EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun x := WithLp.toLp 2 fun j : Fin N ↦ if hj : j.1 < n then x ⟨j.1, hj⟩ else 0
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext j
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext j
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply]
    split_ifs <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ j : Fin N, ‖if hj : j.1 < n then x ⟨j.1, hj⟩ else 0‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2
    let e : Fin n ↪ Fin N := Fin.castLEEmb hle
    have hsub :
        ∑ j ∈ (Finset.univ : Finset (Fin n)).map e,
            ‖if hj : j.1 < n then x ⟨j.1, hj⟩ else 0‖ ^ 2 =
          ∑ j : Fin N, ‖if hj : j.1 < n then x ⟨j.1, hj⟩ else 0‖ ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hnot : ¬ j.1 < n := fun hlt ↦
        hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
    rw [← hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [e, Fin.castLEEmb_apply, i.isLt]

private noncomputable def linearIsometryEquivRange {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ι : H →ₗᵢ[ℂ] K) : H ≃ₗᵢ[ℂ] LinearMap.range ι.toLinearMap :=
  { LinearEquiv.ofInjective ι.toLinearMap ι.injective with
    norm_map' := fun x ↦ by
      change ‖ι x‖ = ‖x‖
      exact ι.norm_map x }

private noncomputable def submoduleMapEquivOfIsometry {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ι : H →ₗᵢ[ℂ] K) (S : Submodule ℂ H) : S ≃ₗᵢ[ℂ] S.map ι.toLinearMap :=
  let φ : S →ₗ[ℂ] S.map ι.toLinearMap :=
    { toFun := fun x ↦ ⟨ι x, Submodule.mem_map_of_mem x.2⟩
      map_add' := fun x y ↦ Subtype.ext (ι.map_add x y)
      map_smul' := fun c x ↦ Subtype.ext (ι.map_smul c x) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y h ↦ Subtype.ext (ι.injective (congrArg Subtype.val h)), fun y ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  { LinearEquiv.ofBijective φ hbij with
    norm_map' := fun x ↦ by
      change ‖ι x‖ = ‖x‖
      exact ι.norm_map x }

private lemma inner_orthogonalProjectionOnto_right {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (U : Submodule ℂ K) (x : K) (v : U) :
    ⟪x, (v : K)⟫_ℂ = ⟪U.orthogonalProjectionOnto x, v⟫_ℂ := by
  rw [← inner_conj_symm (𝕜 := ℂ) x (v : K), ← U.inner_orthogonalProjectionOnto_eq_of_mem_left v x,
    inner_conj_symm]

private lemma isPositive_liftSubmodule {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (U : Submodule ℂ K) {σ : U →ₗ[ℂ] U}
    (hσ : σ.IsPositive) : (liftSubmodule U σ).IsPositive := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · have h1 : ⟪liftSubmodule U σ x, y⟫_ℂ = ⟪σ (U.orthogonalProjectionOnto x),
        U.orthogonalProjectionOnto y⟫_ℂ := by
      rw [liftSubmodule_apply, ← inner_conj_symm (𝕜 := ℂ) _ y,
        inner_orthogonalProjectionOnto_right U y (σ (U.orthogonalProjectionOnto x)),
        inner_conj_symm]
    have h2 : ⟪x, liftSubmodule U σ y⟫_ℂ = ⟪U.orthogonalProjectionOnto x,
        σ (U.orthogonalProjectionOnto y)⟫_ℂ := by
      rw [liftSubmodule_apply, inner_orthogonalProjectionOnto_right U x]
    rw [h1, h2, hσ.isSymmetric]
  · rw [liftSubmodule_apply, inner_re_symm, inner_orthogonalProjectionOnto_right U x]
    exact hσ.re_inner_nonneg_right _

private lemma trace_liftSubmodule_eq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (U : Submodule ℂ K) (σ : U →ₗ[ℂ] U) :
    LinearMap.trace ℂ K (liftSubmodule U σ) = LinearMap.trace ℂ U σ := by
  have h1 : liftSubmodule U σ =
      U.subtype ∘ₗ (σ ∘ₗ U.orthogonalProjectionOnto.toLinearMap) := LinearMap.ext fun _ ↦ rfl
  have h2 : (σ ∘ₗ U.orthogonalProjectionOnto.toLinearMap) ∘ₗ U.subtype = σ :=
    LinearMap.ext fun x ↦ by simp
  rw [h1, LinearMap.trace_comp_comm', h2]

private lemma isDensityOperator_liftSubmodule {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (U : Submodule ℂ K) {σ : U →ₗ[ℂ] U}
    (hσ : IsDensityOperator σ) : IsDensityOperator (liftSubmodule U σ) :=
  ⟨isPositive_liftSubmodule U hσ.isPositive, (trace_liftSubmodule_eq U σ).trans hσ.trace_eq_one⟩

private lemma isSupportedOnSubspace_liftSubmodule_self {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (U : Submodule ℂ K) (σ : U →ₗ[ℂ] U) :
    IsSupportedOnSubspace U (liftSubmodule U σ) := by
  intro w hw
  rw [liftSubmodule_apply, U.orthogonalProjectionOnto_apply_of_mem_orthogonal hw, map_zero]
  rfl

private lemma restrictSubmodule_liftSubmodule_self {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (U : Submodule ℂ K) (σ : U →ₗ[ℂ] U) :
    restrictSubmodule U (liftSubmodule U σ) = σ :=
  LinearMap.ext fun x ↦ by simp

private lemma isSupportedOnSubspace_liftSubmodule_conjOp {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (ι : H →ₗᵢ[ℂ] K) (S : Submodule ℂ H)
    {ρ : H →ₗ[ℂ] H} (hsupp : IsSupportedOnSubspace S ρ) :
    IsSupportedOnSubspace (S.map ι.toLinearMap)
      (liftSubmodule (LinearMap.range ι.toLinearMap) (conjOp (linearIsometryEquivRange ι) ρ)) := by
  let Hsub := LinearMap.range ι.toLinearMap
  let eH := linearIsometryEquivRange ι
  intro w hw
  let u : Hsub := Hsub.orthogonalProjectionOnto w
  let x : H := eH.symm u
  have hx_val : ι x = (u : K) := by
    have heq : eH x = u := eH.apply_symm_apply u
    exact congrArg Subtype.val heq
  have hx_orth : x ∈ Sᗮ := by
    intro s hs
    have hιs_mem : ι s ∈ S.map ι.toLinearMap := Submodule.mem_map_of_mem hs
    have hιs_sub : ι s ∈ Hsub := LinearMap.mem_range.mpr ⟨s, rfl⟩
    calc ⟪s, x⟫_ℂ
        = ⟪ι s, ι x⟫_ℂ := (ι.inner_map_map s x).symm
      _ = ⟪ι s, (u : K)⟫_ℂ := by rw [hx_val]
      _ = ⟪(⟨ι s, hιs_sub⟩ : Hsub), Hsub.orthogonalProjectionOnto w⟫_ℂ := rfl
      _ = ⟪ι s, w⟫_ℂ := Hsub.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨ι s, hιs_sub⟩ w
      _ = 0 := hw (ι s) hιs_mem
  have hρx : ρ x = 0 := hsupp.apply_eq_zero_of_mem_orthogonal hx_orth
  have hconj : conjOp eH ρ u = 0 := by
    rw [conjOp_apply]
    change eH (ρ x) = 0
    rw [hρx, map_zero]
  rw [liftSubmodule_apply]
  change (conjOp eH ρ u : K) = 0
  rw [hconj]
  rfl

private lemma restrictSubmodule_map_liftSubmodule_conjOp {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (ι : H →ₗᵢ[ℂ] K) (S : Submodule ℂ H)
    (A : H →ₗ[ℂ] H) :
    restrictSubmodule (S.map ι.toLinearMap)
        (liftSubmodule (LinearMap.range ι.toLinearMap) (conjOp (linearIsometryEquivRange ι) A)) =
      conjOp (submoduleMapEquivOfIsometry ι S) (restrictSubmodule S A) := by
  let Hsub := LinearMap.range ι.toLinearMap
  let eH := linearIsometryEquivRange ι
  let eS := submoduleMapEquivOfIsometry ι S
  refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦ ?_
  obtain ⟨y', rfl⟩ := eS.surjective y
  obtain ⟨z', rfl⟩ := eS.surjective z
  have hy_val : ((eS y' : S.map ι.toLinearMap) : K) = ι (y' : H) := rfl
  have hz_val : ((eS z' : S.map ι.toLinearMap) : K) = ι (z' : H) := rfl
  have hproj : Hsub.orthogonalProjectionOnto (ι (y' : H)) = eH (y' : H) := by
    apply Subtype.ext
    exact Hsub.starProjection_eq_self_iff.mpr (LinearMap.mem_range.mpr ⟨(y' : H), rfl⟩)
  have hlift : liftSubmodule Hsub (conjOp eH A) (ι (y' : H)) = ι (A (y' : H)) := by
    rw [liftSubmodule_apply, hproj, conjOp_apply, eH.symm_apply_apply]
    rfl
  have h1 : ⟪eS z', restrictSubmodule (S.map ι.toLinearMap)
      (liftSubmodule Hsub (conjOp eH A)) (eS y')⟫_ℂ = ⟪(z' : H), A (y' : H)⟫_ℂ := by
    rw [inner_restrictSubmodule, hz_val, hy_val, hlift, ι.inner_map_map]
  have h2 : ⟪eS z', conjOp eS (restrictSubmodule S A) (eS y')⟫_ℂ = ⟪(z' : H), A (y' : H)⟫_ℂ := by
    rw [conjOp_apply, eS.symm_apply_apply, eS.inner_map_map, inner_restrictSubmodule]
  exact h1.trans h2.symm

private lemma re_trace_mul_pmChannel_le_subspacePMOpt_mul_log_pow_four_fin
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (S : Submodule ℂ H) (hr : 2 ≤ Module.finrank ℂ S) {ρ τ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ)
    {P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re ≤
      suboptimalityLogConst * (Real.log (Module.finrank ℂ S)) ^ 4 * subspacePMOpt H S ρ τ := by
  let r := Module.finrank ℂ S
  let n := Module.finrank ℂ H
  let k := max 1 (Nat.floor (Real.log r))
  let T₀ := Nat.factorial k * k ^ (2 * k) * r ^ k + 1
  by_cases hlarge : T₀ ≤ (n + r - 1) / r
  · exact re_trace_mul_pmChannel_le_subspacePMOpt_mul_log_pow_four_of_large
      S hr hρ hρ_supp hτ hτ_supp hlarge hP
  · have hsmall : (n + r - 1) / r < T₀ := lt_of_not_ge hlarge
    have hceil := le_ceilDiv_mul n r (by omega)
    let N := T₀ * r
    have hn_le_N : n ≤ N := hceil.trans (Nat.mul_le_mul_right r (Nat.le_of_lt hsmall))
    let K := EuclideanSpace ℂ (Fin N)
    let ι : H →ₗᵢ[ℂ] K :=
      (embedEuclidean hn_le_N).comp (stdOrthonormalBasis ℂ H).repr.toLinearIsometry
    let Hsub : Submodule ℂ K := LinearMap.range ι.toLinearMap
    let eH : H ≃ₗᵢ[ℂ] Hsub := linearIsometryEquivRange ι
    let S' : Submodule ℂ K := S.map ι.toLinearMap
    let eS : S ≃ₗᵢ[ℂ] S' := submoduleMapEquivOfIsometry ι S
    have hS'_dim : Module.finrank ℂ S' = r := eS.toLinearEquiv.finrank_eq.symm
    have hr' : 2 ≤ Module.finrank ℂ S' := by rw [hS'_dim]; exact hr
    let ρ' : K →ₗ[ℂ] K := liftSubmodule Hsub (conjOp eH ρ)
    let τ' : K →ₗ[ℂ] K := liftSubmodule Hsub (conjOp eH τ)
    have hρ' : IsDensityOperator ρ' :=
      isDensityOperator_liftSubmodule Hsub ((isDensityOperator_conjOp_iff eH ρ).mpr hρ)
    have hτ' : IsDensityOperator τ' :=
      isDensityOperator_liftSubmodule Hsub ((isDensityOperator_conjOp_iff eH τ).mpr hτ)
    have hρ'_supp : IsSupportedOnSubspace S' ρ' :=
      isSupportedOnSubspace_liftSubmodule_conjOp ι S hρ_supp
    have hτ'_supp : IsSupportedOnSubspace S' τ' :=
      isSupportedOnSubspace_liftSubmodule_conjOp ι S hτ_supp
    have hdim_Hsub : Module.finrank ℂ Hsub = n := eH.toLinearEquiv.finrank_eq.symm
    let P_reidx : Fin (Module.finrank ℂ Hsub) → (H →ₗ[ℂ] H) :=
      fun i ↦ P (finCongr hdim_Hsub i)
    have hP_reidx : IsRankOnePMFamily P_reidx := by
      rw [isRankOnePMFamily_iff]
      refine ⟨fun i ↦ hP.isStarProjection _, fun i ↦ hP.finrank_range_eq_one _,
        fun i j hij ↦ hP.mul_eq_zero_of_ne (fun heq ↦ hij ((finCongr hdim_Hsub).injective heq)),
        ?_⟩
      rw [Fintype.sum_equiv (finCongr hdim_Hsub) _ P (fun _ ↦ rfl)]
      exact hP.sum_eq_one
    let P_sub : Fin (Module.finrank ℂ Hsub) → (Hsub →ₗ[ℂ] Hsub) := conjUnitary eH P_reidx
    have hP_sub : IsRankOnePMFamily P_sub :=
      (isRankOnePMFamily_conjUnitary_iff eH P_reidx).mpr hP_reidx
    let P' : Fin (Module.finrank ℂ K) → (K →ₗ[ℂ] K) := subspaceExtendPM Hsub P_sub
    have hP' : IsRankOnePMFamily P' := isRankOnePMFamily_subspaceExtendPM Hsub hP_sub
    have hK_dim : Module.finrank ℂ K = N := finrank_euclideanSpace_fin
    have hlarge_K :
        let r' := Module.finrank ℂ S'
        let n' := Module.finrank ℂ K
        let k' := max 1 (Nat.floor (Real.log r'))
        let T₀' := Nat.factorial k' * k' ^ (2 * k') * r' ^ k' + 1
        T₀' ≤ (n' + r' - 1) / r' := by
      dsimp only
      rw [hS'_dim, hK_dim]
      have hdiv : (T₀ * r + r - 1) / r = T₀ := by
        have hr0 : 0 < r := by omega
        have h1 : T₀ * r + r - 1 = (r - 1) + r * T₀ := by
          rw [Nat.add_sub_assoc hr0, Nat.add_comm, Nat.mul_comm T₀ r]
        rw [h1, Nat.add_mul_div_left _ _ hr0,
          Nat.div_eq_of_lt (Nat.sub_lt hr0 zero_lt_one), zero_add]
      exact hdiv.ge
    have hbound_K := re_trace_mul_pmChannel_le_subspacePMOpt_mul_log_pow_four_of_large
      S' hr' hρ' hρ'_supp hτ' hτ'_supp hlarge_K hP'
    have htr_eq : (LinearMap.trace ℂ K (τ' * pmChannel P' ρ')).re =
        (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re := by
      rw [re_trace_mul_pmChannel_subspaceExtendPM Hsub P_sub
        (isSupportedOnSubspace_liftSubmodule_self Hsub (conjOp eH ρ)) τ',
        restrictSubmodule_liftSubmodule_self, restrictSubmodule_liftSubmodule_self,
        pmChannel_conjUnitary, ← conjOp_mul, trace_conjOp]
      have hpm_reidx : pmChannel P_reidx ρ = pmChannel P ρ := by
        rw [pmChannel_def, pmChannel_def]
        exact Fintype.sum_equiv (finCongr hdim_Hsub) _ (fun i ↦ P i * ρ * P i) (fun _ ↦ rfl)
      rw [hpm_reidx]
    have hsub_eq : subspacePMOpt K S' ρ' τ' = subspacePMOpt H S ρ τ := by
      rw [subspacePMOpt_eq_ambientPMOpt_restrictSubmodule,
        subspacePMOpt_eq_ambientPMOpt_restrictSubmodule,
        restrictSubmodule_map_liftSubmodule_conjOp,
        restrictSubmodule_map_liftSubmodule_conjOp,
        ambientPMOpt_map_linearIsometryEquiv]
    rwa [htr_eq, hsub_eq, hS'_dim] at hbound_K

/-- Suboptimality overlap bound for ambient projective measurements on an arbitrary
finite-dimensional Hilbert space $H$ (Theorem `\ref{thm:main}`, explicit constant): for any
subspace $\mathcal{S} \le H$ with $r = \dim \mathcal{S} \ge 2$ and any density operators
$\rho, \tau \in D(\mathcal{S})$,
$$\mathrm{ambientPMOpt}(H, \rho, \tau) \le
\mathrm{suboptimalityLogConst} \cdot
  (\log r)^4\,\mathrm{subspacePMOpt}(H, \mathcal{S}, \rho, \tau).$$ -/
theorem ambientPMOpt_le_log_pow_four_mul_subspacePMOpt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (S : Submodule ℂ H) (hr : 2 ≤ Module.finrank ℂ S) {ρ τ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ) :
    ambientPMOpt H ρ τ ≤
      suboptimalityLogConst * (Real.log (Module.finrank ℂ S)) ^ 4 * subspacePMOpt H S ρ τ := by
  let B : Set ℝ := { x : ℝ | ∃ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H),
    IsRankOnePMFamily P ∧ x = (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re }
  have hB_ne : B.Nonempty :=
    ⟨_, ofOrthonormalBasis (stdOrthonormalBasis ℂ H), isRankOnePMFamily_ofOrthonormalBasis _, rfl⟩
  rw [ambientPMOpt_def]
  refine csSup_le hB_ne ?_
  rintro _ ⟨P, hP, rfl⟩
  exact re_trace_mul_pmChannel_le_subspacePMOpt_mul_log_pow_four_fin
    S hr hρ hρ_supp hτ hτ_supp hP

/-- Overlap upper bound for any finite-indexed ambient rank-one projective measurement
$\mathcal{P}$ (Section 4.6, general $n$):
$\mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{P}[\rho]) \le
\mathrm{suboptimalityLogConst} \cdot (\log \dim \mathcal{S})^4\,
\mathrm{subspacePMOpt}(H, \mathcal{S}, \rho, \tau)$. -/
theorem re_trace_mul_pmChannel_le_subspacePMOpt_mul_log_pow_four
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [Fintype ι] (S : Submodule ℂ H) (hr : 2 ≤ Module.finrank ℂ S) {ρ τ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ)
    {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re ≤
      suboptimalityLogConst * (Real.log (Module.finrank ℂ S)) ^ 4 * subspacePMOpt H S ρ τ :=
  (re_trace_mul_pmChannel_le_ambientPMOpt hP ρ τ).trans
    (ambientPMOpt_le_log_pow_four_mul_subspacePMOpt S hr hρ hρ_supp hτ hτ_supp)

/-- Main suboptimality bound (Section 3, Theorem `\ref{thm:main}`): there exists a universal
constant $c > 0$ such that for every finite-dimensional complex Hilbert space $H$, every subspace
$\mathcal{S} \le H$ of dimension $r = \dim \mathcal{S} \ge 2$, and every
$\rho, \tau \in D(\mathcal{S})$,
$$\max_{\mathcal{P} \in P(H)} \mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{P}[\rho]) \le
c (\log r)^4 \max_{\mathcal{Q} \in P(\mathcal{S})}
  \mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{Q}[\rho]).$$ -/
theorem main_suboptimality_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        (S : Submodule ℂ H), 2 ≤ Module.finrank ℂ S →
        ∀ {ρ τ : H →ₗ[ℂ] H}, IsDensityOperator ρ → IsSupportedOnSubspace S ρ →
          IsDensityOperator τ → IsSupportedOnSubspace S τ →
          ambientPMOpt H ρ τ ≤
            c * (Real.log (Module.finrank ℂ S)) ^ 4 * subspacePMOpt H S ρ τ :=
  ⟨suboptimalityLogConst, suboptimalityLogConst_pos, fun S hr _ _ hρ hρ_supp hτ hτ_supp ↦
    ambientPMOpt_le_log_pow_four_mul_subspacePMOpt S hr hρ hρ_supp hτ hτ_supp⟩

/-- Explicit polylogarithmic bound on the suboptimality ratio $K_{n, r} \le
\mathrm{suboptimalityLogConst} \cdot (\log r)^4$ for all $n \ge r \ge 2$. -/
theorem subspaceSuboptimalityRatio_le_const_mul_log_pow_four {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    subspaceSuboptimalityRatio n r ≤ suboptimalityLogConst * (Real.log r) ^ 4 := by
  refine le_subspaceSuboptimalityRatio_of_forall_le (by omega) hrn
    fun S ρ τ hS_dim hρ hρ_supp hτ hτ_supp ↦ ?_
  have hrS : 2 ≤ Module.finrank ℂ S := hS_dim ▸ hr
  simpa only [hS_dim] using
    ambientPMOpt_le_log_pow_four_mul_subspacePMOpt S hrS hρ hρ_supp hτ hτ_supp

/-- Main bound on the suboptimality ratio (Section 1, Eq. `\eqref{thm:intro_main}` and Section 3,
Theorem `\ref{thm:main}`): there exists a universal constant $c > 0$ such that for all
$n \ge r \ge 2$, $K_{n, r} \le c (\log r)^4$. -/
theorem subspaceSuboptimalityRatio_le_log_pow_four :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n r : ℕ), 2 ≤ r → r ≤ n → subspaceSuboptimalityRatio n r ≤ c * (Real.log r) ^ 4 :=
  ⟨suboptimalityLogConst, suboptimalityLogConst_pos,
    fun _ _ hr hrn ↦ subspaceSuboptimalityRatio_le_const_mul_log_pow_four hr hrn⟩

private lemma exists_subspacePM_maximizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (ρ τ : H →ₗ[ℂ] H) :
    ∃ Qstar : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S), IsRankOnePMFamily Qstar ∧
      (LinearMap.trace ℂ S
        (restrictSubmodule S τ * pmChannel Qstar (restrictSubmodule S ρ))).re =
        subspacePMOpt H S ρ τ := by
  let Q₀ : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S) :=
    ofOrthonormalBasis (stdOrthonormalBasis ℂ S)
  obtain ⟨Qstar, hQstar, hmax⟩ := exists_pm_re_trace_max
    (restrictSubmodule S τ) (restrictSubmodule S ρ)
    (Q := Q₀) (isRankOnePMFamily_ofOrthonormalBasis (stdOrthonormalBasis ℂ S))
  refine ⟨Qstar, hQstar, le_antisymm (re_trace_mul_pmChannel_le_subspacePMOpt S hQstar ρ τ) ?_⟩
  let B : Set ℝ := { x : ℝ | ∃ Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S),
    IsRankOnePMFamily Q ∧
      x = (LinearMap.trace ℂ S (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re }
  have hB_ne : B.Nonempty := ⟨_, Q₀, isRankOnePMFamily_ofOrthonormalBasis _, rfl⟩
  rw [subspacePMOpt_def]
  refine csSup_le hB_ne ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact hmax Q hQ

private lemma frobeniusNormSq_restrictSubmodule_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S : Submodule ℂ H) {τ : H →ₗ[ℂ] H}
    (hτ : τ.IsSymmetric) (hτ_supp : IsSupportedOnSubspace S τ) :
    frobeniusNormSq (restrictSubmodule S τ) = frobeniusNormSq τ := by
  conv_rhs => rw [← liftSubmodule_restrictSubmodule S hτ hτ_supp]
  exact (frobeniusNormSq_liftSubmodule S (restrictSubmodule S τ)).symm

/-- Explicit-constant Procrustes approximation inequality (Section 3, Corollary
`\ref{cor:approximation_inequality}`, Eq. `\eqref{eqn:approximation_inequality}`, repaired with
$r \ge 2$): for any subspace $\mathcal{S} \le H$ of dimension $r \ge 2$ and density operators
$\rho, \tau \in D(\mathcal{S})$,
$$\inf_{\mathcal{Q} \in P(\mathcal{S})} \Bigl(
\mathbb{E}_{X \sim \mu(\rho, \mathcal{Q})}[\|\tau - X\|_F^2] -
2 (\mathrm{suboptimalityLogConst} \cdot (\log r)^4 - 1)\,
\mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{Q}[\rho]) \Bigr) \le
\mathrm{procrustesMinOpt}(H, \rho, \tau).$$ -/
theorem cor_approximation_inequality_explicit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (hr : 2 ≤ Module.finrank ℂ S) {ρ τ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    (hρ_supp : IsSupportedOnSubspace S ρ) (hτ : IsDensityOperator τ)
    (hτ_supp : IsSupportedOnSubspace S τ) :
    sInf { x : ℝ | ∃ Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S), IsRankOnePMFamily Q ∧
      x = procrustesExpectedDistSq Q (restrictSubmodule S ρ) (restrictSubmodule S τ) -
        2 * (suboptimalityLogConst * (Real.log (Module.finrank ℂ S)) ^ 4 - 1) *
          (LinearMap.trace ℂ S
            (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re } ≤
      procrustesMinOpt H ρ τ := by
  set r := Module.finrank ℂ S
  set c := suboptimalityLogConst
  have hρS : IsDensityOperator (restrictSubmodule S ρ) :=
    isDensityOperator_restrictSubmodule S hρ hρ_supp
  have hτS : IsDensityOperator (restrictSubmodule S τ) :=
    isDensityOperator_restrictSubmodule S hτ hτ_supp
  have hnorm_eq : frobeniusNormSq (restrictSubmodule S τ) = frobeniusNormSq τ :=
    frobeniusNormSq_restrictSubmodule_eq S hτ.isPositive.isSymmetric hτ_supp
  have hbdd : BddBelow { x : ℝ | ∃ Q : Fin r → (S →ₗ[ℂ] S), IsRankOnePMFamily Q ∧
      x = procrustesExpectedDistSq Q (restrictSubmodule S ρ) (restrictSubmodule S τ) -
        2 * (c * (Real.log r) ^ 4 - 1) *
          (LinearMap.trace ℂ S
            (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re } := by
    refine ⟨frobeniusNormSq τ + 1 - 2 * (c * (Real.log r) ^ 4), ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have hpro := procrustesExpectedDistSq_eq_sub_two_mul_overlap hQ hρS (restrictSubmodule S τ)
    have hle1 := re_trace_mul_pmChannel_le_one hQ hρS hτS
    have hc_nn : 0 ≤ 2 * (c * (Real.log r) ^ 4) := by
      have hc0 := suboptimalityLogConst_pos
      positivity
    rw [hpro, hnorm_eq]
    have hexp :
        frobeniusNormSq τ + 1 - 2 * (LinearMap.trace ℂ S
            (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re -
          2 * (c * (Real.log r) ^ 4 - 1) *
            (LinearMap.trace ℂ S
              (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re =
          frobeniusNormSq τ + 1 - 2 * (c * (Real.log r) ^ 4) *
            (LinearMap.trace ℂ S
              (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re := by
      ring
    rw [hexp]
    linarith [mul_le_mul_of_nonneg_left hle1 hc_nn]
  obtain ⟨Qstar, hQstar, hQstar_eq⟩ := exists_subspacePM_maximizer S ρ τ
  have hmem :
      procrustesExpectedDistSq Qstar (restrictSubmodule S ρ) (restrictSubmodule S τ) -
        2 * (c * (Real.log r) ^ 4 - 1) *
          (LinearMap.trace ℂ S
            (restrictSubmodule S τ * pmChannel Qstar (restrictSubmodule S ρ))).re ∈
      { x : ℝ | ∃ Q : Fin r → (S →ₗ[ℂ] S), IsRankOnePMFamily Q ∧
        x = procrustesExpectedDistSq Q (restrictSubmodule S ρ) (restrictSubmodule S τ) -
          2 * (c * (Real.log r) ^ 4 - 1) *
            (LinearMap.trace ℂ S
              (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re } :=
    ⟨Qstar, hQstar, rfl⟩
  have hval_le :
      procrustesExpectedDistSq Qstar (restrictSubmodule S ρ) (restrictSubmodule S τ) -
        2 * (c * (Real.log r) ^ 4 - 1) *
          (LinearMap.trace ℂ S
            (restrictSubmodule S τ * pmChannel Qstar (restrictSubmodule S ρ))).re ≤
        procrustesMinOpt H ρ τ := by
    have hpro := procrustesExpectedDistSq_eq_sub_two_mul_overlap hQstar hρS (restrictSubmodule S τ)
    have hmin := procrustesMinOpt_eq_sub_two_mul_ambientPMOpt hρ τ
    have hopt := ambientPMOpt_le_log_pow_four_mul_subspacePMOpt S hr hρ hρ_supp hτ hτ_supp
    rw [hpro, hnorm_eq, hQstar_eq, hmin]
    linarith
  exact (csInf_le hbdd hmem).trans hval_le

/-- Procrustes approximation inequality (Section 3, Corollary `\ref{cor:approximation_inequality}`,
Eq. `\eqref{eqn:approximation_inequality}`, repaired with $r \ge 2$): there exists a universal
constant $c > 0$ such that for any finite-dimensional complex Hilbert space $H$, any subspace
$\mathcal{S} \le H$ with $\dim \mathcal{S} \ge 2$, and any density operators
$\rho, \tau \in D(\mathcal{S})$,
$$\inf_{\mathcal{Q} \in P(\mathcal{S})} \Bigl(
\mathbb{E}_{X \sim \mu(\rho, \mathcal{Q})}[\|\tau - X\|_F^2] -
2 (c (\log \dim \mathcal{S})^4 - 1)\,
\mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{Q}[\rho]) \Bigr) \le
\mathrm{procrustesMinOpt}(H, \rho, \tau).$$ -/
theorem cor_approximation_inequality :
    ∃ c : ℝ, 0 < c ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        (S : Submodule ℂ H), 2 ≤ Module.finrank ℂ S →
        ∀ {ρ τ : H →ₗ[ℂ] H}, IsDensityOperator ρ → IsSupportedOnSubspace S ρ →
          IsDensityOperator τ → IsSupportedOnSubspace S τ →
          sInf { x : ℝ | ∃ Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S), IsRankOnePMFamily Q ∧
            x = procrustesExpectedDistSq Q (restrictSubmodule S ρ) (restrictSubmodule S τ) -
              2 * (c * (Real.log (Module.finrank ℂ S)) ^ 4 - 1) *
                (LinearMap.trace ℂ S
                  (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re } ≤
            procrustesMinOpt H ρ τ :=
  ⟨suboptimalityLogConst, suboptimalityLogConst_pos, fun S hr _ _ hρ hρ_supp hτ hτ_supp ↦
    cor_approximation_inequality_explicit S hr hρ hρ_supp hτ hτ_supp⟩

/-- Optimum-level formulation of Corollary `\ref{cor:approximation_inequality}` (repaired with
$r \ge 2$): there exists $c > 0$ such that
$\mathrm{procrustesSubspaceMinOpt}(H, \mathcal{S}, \rho, \tau) -
2 (c (\log \dim \mathcal{S})^4 - 1)\,\mathrm{subspacePMOpt}(H, \mathcal{S}, \rho, \tau) \le
\mathrm{procrustesMinOpt}(H, \rho, \tau)$. -/
theorem cor_approximation_inequality_opt :
    ∃ c : ℝ, 0 < c ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        (S : Submodule ℂ H), 2 ≤ Module.finrank ℂ S →
        ∀ {ρ τ : H →ₗ[ℂ] H}, IsDensityOperator ρ → IsSupportedOnSubspace S ρ →
          IsDensityOperator τ → IsSupportedOnSubspace S τ →
          procrustesSubspaceMinOpt H S ρ τ -
            2 * (c * (Real.log (Module.finrank ℂ S)) ^ 4 - 1) * subspacePMOpt H S ρ τ ≤
            procrustesMinOpt H ρ τ := by
  refine ⟨suboptimalityLogConst, suboptimalityLogConst_pos,
    fun {H} _ _ _ S hr {ρ τ} hρ hρ_supp hτ hτ_supp ↦ ?_⟩
  have hopt := ambientPMOpt_le_log_pow_four_mul_subspacePMOpt S hr hρ hρ_supp hτ hτ_supp
  have hexp :
      2 * (suboptimalityLogConst * (Real.log (Module.finrank ℂ S)) ^ 4 - 1) *
          subspacePMOpt H S ρ τ =
        2 * (suboptimalityLogConst * (Real.log (Module.finrank ℂ S)) ^ 4 *
          subspacePMOpt H S ρ τ) - 2 * subspacePMOpt H S ρ τ := by
    ring
  rw [procrustesSubspaceMinOpt_eq_sub_two_mul_subspacePMOpt S hρ hρ_supp hτ hτ_supp,
    procrustesMinOpt_eq_sub_two_mul_ambientPMOpt hρ τ]
  linarith

end SmallNAndMainTheorems

/-! ### Conjecture 5 Conditional Consequences and Concrete Non-Vacuity Witness -/

section ConjectureAndWitness

/-- Conditional consequence of `QuantumInformation.SubspacePMSuboptimalityConjecture` (Section 5,
Conjecture `\ref{conj:C_is_one}`): if Conjecture 5 holds, then there exists a
dimension-independent universal constant $C \ge 1$ bounding
$\mathrm{ambientPMOpt}(H, \rho, \tau) \le C\,\mathrm{subspacePMOpt}(H, \mathcal{S}, \rho, \tau)$
for all subspaces $\mathcal{S} \le H$ and supported density operators $\rho, \tau$. -/
theorem ambientPMOpt_le_of_suboptimalityConjecture
    (hConj : QuantumInformation.SubspacePMSuboptimalityConjecture) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        (S : Submodule ℂ H), 1 ≤ Module.finrank ℂ S →
        ∀ {ρ τ : H →ₗ[ℂ] H}, IsDensityOperator ρ → IsSupportedOnSubspace S ρ →
          IsDensityOperator τ → IsSupportedOnSubspace S τ →
          ambientPMOpt H ρ τ ≤ C * subspacePMOpt H S ρ τ := by
  obtain ⟨C, hC1, hC⟩ := QuantumInformation.subspaceSuboptimalityConjecture_iff.mp hConj
  refine ⟨C, hC1, fun {H} _ _ _ S hdim {ρ τ} hρ hρ_supp hτ hτ_supp ↦ ?_⟩
  exact (ambientPMOpt_le_subspaceSuboptimalityRatio_mul S hdim hρ hρ_supp hτ hτ_supp).trans
    (mul_le_mul_of_nonneg_right
      (hC (Module.finrank ℂ H) (Module.finrank ℂ S) hdim (Submodule.finrank_le S))
      (subspacePMOpt_nonneg S hρ.isPositive hτ.isPositive))

/-- Conditional Procrustes approximation under
`QuantumInformation.SubspacePMSuboptimalityConjecture`
(Section 5, Conjecture `\ref{conj:C_is_one}`): if Conjecture 5 holds, then there exists a
dimension-independent constant $C \ge 1$ such that
$\mathrm{procrustesSubspaceMinOpt}(H, \mathcal{S}, \rho, \tau) -
2 (C - 1)\,\mathrm{subspacePMOpt}(H, \mathcal{S}, \rho, \tau) \le
\mathrm{procrustesMinOpt}(H, \rho, \tau)$. -/
theorem procrustes_approximation_of_suboptimalityConjecture
    (hConj : QuantumInformation.SubspacePMSuboptimalityConjecture) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        (S : Submodule ℂ H), 1 ≤ Module.finrank ℂ S →
        ∀ {ρ τ : H →ₗ[ℂ] H}, IsDensityOperator ρ → IsSupportedOnSubspace S ρ →
          IsDensityOperator τ → IsSupportedOnSubspace S τ →
          procrustesSubspaceMinOpt H S ρ τ - 2 * (C - 1) * subspacePMOpt H S ρ τ ≤
            procrustesMinOpt H ρ τ := by
  obtain ⟨C, hC1, hC⟩ := ambientPMOpt_le_of_suboptimalityConjecture hConj
  refine ⟨C, hC1, fun {H} _ _ _ S hdim {ρ τ} hρ hρ_supp hτ hτ_supp ↦ ?_⟩
  have hopt := hC S hdim hρ hρ_supp hτ hτ_supp
  have hexp : 2 * (C - 1) * subspacePMOpt H S ρ τ =
      2 * (C * subspacePMOpt H S ρ τ) - 2 * subspacePMOpt H S ρ τ := by
    ring
  rw [procrustesSubspaceMinOpt_eq_sub_two_mul_subspacePMOpt S hρ hρ_supp hτ hτ_supp,
    procrustesMinOpt_eq_sub_two_mul_ambientPMOpt hρ τ]
  linarith

/-- Concrete intended-domain non-vacuity witness on $\mathcal{H} = \mathbb{C}^4$ with
$2$-dimensional subspace $\mathcal{S} = \mathrm{span}\{e_0, e_1\}$ ($r = 2 \ge 2$) and distinct
density operators $\rho = |e_0\rangle\langle e_0| \ne \tau = |+\rangle\langle +|$ supported on
$\mathcal{S}$, verifying that all hypotheses and conclusions of Theorem `\ref{thm:main}`,
Eq. `\eqref{thm:intro_main}`, and Corollary `\ref{cor:approximation_inequality}` are jointly
inhabited on non-degenerate objects. -/
theorem exists_suboptimality_main_witness :
    let H := EuclideanSpace ℂ (Fin 4)
    ∃ (S : Submodule ℂ H) (ρ τ : H →ₗ[ℂ] H),
      Module.finrank ℂ H = 4 ∧
      Module.finrank ℂ S = 2 ∧
      IsDensityOperator ρ ∧ IsSupportedOnSubspace S ρ ∧
      IsDensityOperator τ ∧ IsSupportedOnSubspace S τ ∧
      ρ ≠ τ ∧
      1 / 2 ≤ subspacePMOpt H S ρ τ ∧
      ambientPMOpt H ρ τ ≤
        suboptimalityLogConst * (Real.log 2) ^ 4 * subspacePMOpt H S ρ τ ∧
      1 ≤ subspaceSuboptimalityRatio 4 2 ∧
      subspaceSuboptimalityRatio 4 2 ≤ suboptimalityLogConst * (Real.log 2) ^ 4 ∧
      procrustesSubspaceMinOpt H S ρ τ -
        2 * (suboptimalityLogConst * (Real.log 2) ^ 4 - 1) * subspacePMOpt H S ρ τ ≤
        procrustesMinOpt H ρ τ := by
  let H := EuclideanSpace ℂ (Fin 4)
  let b := EuclideanSpace.basisFun (Fin 4) ℂ
  let v : Fin 2 → H := fun i ↦ b (Fin.castLE (by decide) i)
  have hv_ortho : Orthonormal ℂ v :=
    b.orthonormal.comp (Fin.castLE _) fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  have hS_dim : Module.finrank ℂ S = 2 := by
    rw [finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_fin]
  have hb0_mem : b 0 ∈ S := Submodule.subset_span ⟨(0 : Fin 2), rfl⟩
  have hb1_mem : b 1 ∈ S := Submodule.subset_span ⟨(1 : Fin 2), rfl⟩
  let u : H := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (b 0 + b 1)
  have hu_mem : u ∈ S := S.smul_mem _ (S.add_mem hb0_mem hb1_mem)
  have hb01 : ⟪b 0, b 1⟫_ℂ = 0 := b.orthonormal.2 (by decide)
  have hb10 : ⟪b 1, b 0⟫_ℂ = 0 := b.orthonormal.2 (by decide)
  have hb00 : ⟪b 0, b 0⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 0]
  have hb11 : ⟪b 1, b 1⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 1]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖b 0 + b 1‖ ^ 2 = 2 := by
      have hinner : ⟪b 0 + b 1, b 0 + b 1⟫_ℂ = (2 : ℂ) := by
        simp only [inner_add_left, inner_add_right, hb00, hb01, hb10, hb11]
        norm_num
      have hre : (⟪b 0 + b 1, b 0 + b 1⟫_ℂ).re = ‖b 0 + b 1‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [← hre, hinner]
      norm_num
    have hnsq : ‖u‖ ^ 2 = 1 := by
      dsimp only [u]
      rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg 2)),
        mul_pow, one_div_pow, Real.sq_sqrt (by norm_num), hsq]
      norm_num
    nlinarith [norm_nonneg u]
  let ρ : H →ₗ[ℂ] H := (InnerProductSpace.rankOne ℂ (b 0) (b 0) : H →ₗ[ℂ] H)
  let τ : H →ₗ[ℂ] H := (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H)
  have hρ : IsDensityOperator ρ := isDensityOperator_rankOne (b.orthonormal.1 0)
  have hτ : IsDensityOperator τ := isDensityOperator_rankOne hu_norm
  have hρ_supp : IsSupportedOnSubspace S ρ := isSupportedOnSubspace_rankOne hb0_mem
  have hτ_supp : IsSupportedOnSubspace S τ := isSupportedOnSubspace_rankOne hu_mem
  have hne : ρ ≠ τ := by
    intro heq
    have hinner_l : ⟪b 1, ρ (b 0)⟫_ℂ = 0 := by
      simp [ρ, hb10]
    have hinner_r : ⟪b 1, τ (b 0)⟫_ℂ = (1 / 2 : ℂ) := by
      have hub0 : ⟪u, b 0⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        simp only [u, inner_smul_left, inner_add_left, hb00, hb10, add_zero, mul_one,
          Complex.conj_ofReal]
      have hb1u : ⟪b 1, u⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        simp only [u, inner_smul_right, inner_add_right, hb10, hb11, zero_add, mul_one]
      simp only [τ, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right,
        hub0, hb1u]
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hbad : (0 : ℂ) = 1 / 2 := by
      rw [← hinner_l, heq, hinner_r]
    norm_num at hbad
  have hdimH : Module.finrank ℂ H = 4 := finrank_euclideanSpace_fin
  have hr2 : 2 ≤ Module.finrank ℂ S := by omega
  have hinv := inv_finrank_le_subspacePMOpt S (by omega) hρ hρ_supp hτ hτ_supp
  rw [hS_dim] at hinv
  have hmain := ambientPMOpt_le_log_pow_four_mul_subspacePMOpt S hr2 hρ hρ_supp hτ hτ_supp
  rw [hS_dim] at hmain
  have hratio_lb : 1 ≤ subspaceSuboptimalityRatio 4 2 :=
    one_le_subspaceSuboptimalityRatio (by decide) (by decide)
  have hratio_ub : subspaceSuboptimalityRatio 4 2 ≤ suboptimalityLogConst * (Real.log 2) ^ 4 :=
    subspaceSuboptimalityRatio_le_const_mul_log_pow_four (by decide) (by decide)
  have hpro_corr :
      procrustesSubspaceMinOpt H S ρ τ -
        2 * (suboptimalityLogConst * (Real.log 2) ^ 4 - 1) * subspacePMOpt H S ρ τ ≤
        procrustesMinOpt H ρ τ := by
    have hmain2 : ambientPMOpt H ρ τ ≤
        suboptimalityLogConst * (Real.log 2) ^ 4 * subspacePMOpt H S ρ τ := by
      simpa using hmain
    have hexp :
        2 * (suboptimalityLogConst * (Real.log 2) ^ 4 - 1) * subspacePMOpt H S ρ τ =
          2 * (suboptimalityLogConst * (Real.log 2) ^ 4 * subspacePMOpt H S ρ τ) -
            2 * subspacePMOpt H S ρ τ := by
      ring
    rw [procrustesSubspaceMinOpt_eq_sub_two_mul_subspacePMOpt S hρ hρ_supp hτ hτ_supp,
      procrustesMinOpt_eq_sub_two_mul_ambientPMOpt hρ τ]
    linarith
  exact ⟨S, ρ, τ, hdimH, hS_dim, hρ, hρ_supp, hτ, hτ_supp, hne,
    by simpa using hinv, hmain, hratio_lb, hratio_ub, hpro_corr⟩

end ConjectureAndWitness

end Papers.arxiv_2412_12413
