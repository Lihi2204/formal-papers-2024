module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Agliari, Domenico Luongo, Alberto
   Fachechi, "A spectral approach to Hebbian-like neural networks", arXiv:2401.16114,
   https://arxiv.org/abs/2401.16114, DOI: https://doi.org/10.1016/j.amc.2024.128689. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2401_16114.LimitingSpectrum
public import Papers.arxiv_2401_16114.RetrievalDynamics

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.MarchenkoPastur.Moments

/-!
# Stored-Pattern Stability, Noisy Attractiveness, Asymptotics, and Centered Third Moment

Proposition 2, Remark 7, Hopfield (`t = 0`) and large-dreaming (`t ≫ 1`) asymptotics, and Remark 8
from Elena Agliari, Alberto Fachechi, and Domenico Luongo, *A spectral approach to Hebbian-like
neural networks* (`arXiv:2401.16114v1`), formalized under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2401_16114.empiricalStabilityMoment1`,
  `Papers.arxiv_2401_16114.empiricalStabilityMoment2`,
  `Papers.arxiv_2401_16114.limitingStabilityMoment1`,
  `Papers.arxiv_2401_16114.limitingStabilityMoment2`,
  `Papers.arxiv_2401_16114.ae_tendsto_empiricalStabilityMoment1`,
  `Papers.arxiv_2401_16114.ae_tendsto_empiricalStabilityMoment2`
* `Papers.arxiv_2401_16114.empiricalAttractivenessMoment1`,
  `Papers.arxiv_2401_16114.integral_noisyAttractiveness_moment1`,
  `Papers.arxiv_2401_16114.integral_noisyAttractiveness_moment2`,
  `Papers.arxiv_2401_16114.limitingAttractivenessMoment1`,
  `Papers.arxiv_2401_16114.limitingAttractivenessMoment2`,
  `Papers.arxiv_2401_16114.ae_tendsto_empiricalAttractivenessMoment1`,
  `Papers.arxiv_2401_16114.ae_tendsto_empiricalAttractivenessMoment2`
* `Papers.arxiv_2401_16114.integral_basicLimitingMeasure`,
  `Papers.arxiv_2401_16114.integral_sq_basicLimitingMeasure`,
  `Papers.arxiv_2401_16114.limitingStabilityMoment1_eq_mp`,
  `Papers.arxiv_2401_16114.limitingStabilityMoment2_eq_mp`,
  `Papers.arxiv_2401_16114.limitingStabilityMoment1_zero`,
  `Papers.arxiv_2401_16114.limitingStabilityMoment2_zero`,
  `Papers.arxiv_2401_16114.hopfield_stability_magnetization_zero`,
  `Papers.arxiv_2401_16114.isBigO_limitingStabilityMoment1_atTop`,
  `Papers.arxiv_2401_16114.isBigO_limitingStabilityMoment2_atTop`,
  `Papers.arxiv_2401_16114.isBigO_dreamingStabilityArg_atTop`
* `Papers.arxiv_2401_16114.integral_centered_cube_biasedRademacher`,
  `Papers.arxiv_2401_16114.integral_centered_triple_prod_iidBiasedRademacher`,
  `Papers.arxiv_2401_16114.integral_centered_cube_noisyAttractiveness`,
  `Papers.arxiv_2401_16114.exists_basicCouplingMatrix_thirdCenteredMoment_ne_posFormula`,
  `Papers.arxiv_2401_16114.abs_avg_thirdCenteredMoment_noisyAttractiveness_le`,
  `Papers.arxiv_2401_16114.ae_tendsto_thirdCenteredMomentBound`

## Source correspondence
* `AFL_RMT_2023_AMC.tex` (`arXiv:2401.16114v1`): Proposition 2
  (`\label{prop:pattern_computations}`, `\label{eq:patt_c1_stab}`–`\label{eq:patt_c2_attr}`,
  lines 449–465), Hopfield & large-dreaming expansions (lines 497–510), Appendix D (`\label{app:D}`,
  lines 749–775), Remark 7 (`\label{eq:tgg1_c1}`, lines 779–791), and
  Remark 8 (lines 792–812).

## Formalization Notes
* In Remark 8 (`AFL_RMT_2023_AMC.tex`, lines 797–800 of `arXiv:2401.16114v1`), the centered third
  moment of `η_j ∼ Rad(p)` is written with `+2 p (1 - p^2)` instead of `-2 p (1 - p^2)`
  (`integral_centered_cube_biasedRademacher`, `integral_centered_cube_noisyAttractiveness`). For
  `N = 2, P = 1, t = 0, p = 1 / 2`, and `ξ = (1, 1)`, the empirical average of the third centered
  moment is `-3 / 16` whereas the printed `+2 p (1 - p^2)` formula gives `+3 / 16`
  (`exists_basicCouplingMatrix_thirdCenteredMoment_ne_posFormula`). Taking absolute values cancels
  the sign, so the upper bound on lines 803–806 holds unchanged
  (`abs_avg_thirdCenteredMoment_noisyAttractiveness_le`, `ae_tendsto_thirdCenteredMomentBound`).
-/

public section

namespace Papers.arxiv_2401_16114

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology Unitary
open scoped ENNReal NNReal Matrix

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∫ ω, (∑ a ∈ s, f a ω) ∂μ = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_sum_finset s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (f := f a) (g := fun ω ↦ ∑ b ∈ s, f b ω) h1 h2,
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma isSymm_basicCouplingMatrix {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) :
    (basicCouplingMatrix ξ t).IsSymm := by
  rw [basicCouplingMatrix_def]; exact isSymm_dreamingCouplingMatrix (N : ℝ) ξ t

private lemma trace_sq_of_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    (A ^ 2).trace = ∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA.apply j i]

private lemma neuronStability_sq_of_isBinarySpin {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    {x : Fin N → ℝ} (hx : IsBinarySpin x) (i : Fin N) :
    (neuronStability J x i) ^ 2 = ∑ j : Fin N, ∑ k : Fin N, J i j * J i k * x j * x k := by
  rw [neuronStability_eq_sum_mul, mul_pow, hx.sq_eq_one i, mul_one, sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### Finite-`N` pattern stability moments, trace identities, and spectral integrals -/

/-- Empirical first moment `(1 / (N P)) ∑_{μ, i} Δ_i(ξ^μ)` of stored-pattern stability. -/
noncomputable def empiricalStabilityMoment1 {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) : ℝ :=
  (1 / ((N : ℝ) * (P : ℝ))) *
    ∑ μ : Fin P, ∑ i : Fin N, neuronStability (basicCouplingMatrix ξ t) (ξ μ) i

/-- Definitional unfolding of `empiricalStabilityMoment1`. -/
theorem empiricalStabilityMoment1_def {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) :
    empiricalStabilityMoment1 ξ t = (1 / ((N : ℝ) * (P : ℝ))) *
      ∑ μ : Fin P, ∑ i : Fin N, neuronStability (basicCouplingMatrix ξ t) (ξ μ) i := by rfl

/-- Empirical second moment `(1 / (N P)) ∑_{μ, i} Δ_i(ξ^μ)^2` of stored-pattern stability. -/
noncomputable def empiricalStabilityMoment2 {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) : ℝ :=
  (1 / ((N : ℝ) * (P : ℝ))) *
    ∑ μ : Fin P, ∑ i : Fin N, (neuronStability (basicCouplingMatrix ξ t) (ξ μ) i) ^ 2

/-- Definitional unfolding of `empiricalStabilityMoment2`. -/
theorem empiricalStabilityMoment2_def {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) :
    empiricalStabilityMoment2 ξ t = (1 / ((N : ℝ) * (P : ℝ))) *
      ∑ μ : Fin P, ∑ i : Fin N, (neuronStability (basicCouplingMatrix ξ t) (ξ μ) i) ^ 2 := by rfl

private lemma trace_conjStarAlgAut_diagonal {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    (f : Fin N → ℝ) : (conjStarAlgAut ℝ _ U (Matrix.diagonal f)).trace = ∑ i : Fin N, f i := by
  rw [conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.star_mul_self_of_mem U.2, Matrix.one_mul, Matrix.trace_diagonal]

private lemma trace_pow_basicCoupling_mul_hebbian {P N : ℕ} [NeZero N]
    (ξ : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (basicCouplingMatrix ξ t ^ k * basicHebbianMatrix ξ).trace = (N : ℝ) *
      ∫ lam, lam ^ (k + 1) / (1 + t * (1 - lam)) ∂((basicCouplingMatrix ξ t).spectralMeasure
        (isHermitian_basicCouplingMatrix ξ t) : Measure ℝ) := by
  have hD : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hPSD : (basicHebbianMatrix ξ).PosSemidef := by
    rw [basicHebbianMatrix_def]; exact posSemidef_hebbianCouplingMatrix hD.le ξ
  set hH := isHermitian_basicHebbianMatrix ξ
  set U := hH.eigenvectorUnitary; set ev := hH.eigenvalues
  have hd_nn : ∀ i : Fin N, 0 ≤ ev i := fun i ↦ by
    have hEq : hH = hPSD.isHermitian := Subsingleton.elim _ _
    dsimp [ev]; rw [hEq]; exact hPSD.eigenvalues_nonneg i
  have hden : ∀ i : Fin N, 1 + t * ev i ≠ 0 := fun i ↦ by have := hd_nn i; positivity
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) + t • basicHebbianMatrix ξ =
      conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ 1 + t * ev i) := by
    rw [show (1 : Matrix (Fin N) (Fin N) ℝ) + t • basicHebbianMatrix ξ =
      1 - (-t) • basicHebbianMatrix ξ by simp [sub_eq_add_neg]]
    simpa [U, ev, neg_mul, sub_eq_add_neg] using hH.one_sub_smul_eq_conjStarAlgAut_diagonal (-t)
  have hJ0 : basicHebbianMatrix ξ = conjStarAlgAut ℝ _ U (Matrix.diagonal ev) := by
    simpa [U, ev] using hH.spectral_theorem
  set D := Matrix.diagonal fun i : Fin N ↦ 1 + t * ev i
  set Dinv := Matrix.diagonal fun i : Fin N ↦ (1 + t * ev i)⁻¹
  have hDDinv : D * Dinv = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D, Dinv, mul_inv_cancel₀ (hden i)]
    · simp [D, Dinv, hij]
  have hJt : basicCouplingMatrix ξ t =
      conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ eigenvalueStream t (ev i)) := by
    rw [basicCouplingMatrix_def, dreamingCouplingMatrix_eq_hebbian_mul_inv hD ht ξ,
      ← basicHebbianMatrix_def, Matrix.smul_mul, h1,
      show (conjStarAlgAut ℝ _ U D)⁻¹ = conjStarAlgAut ℝ _ U Dinv from
        Matrix.inv_eq_right_inv (by rw [← map_mul, hDDinv, map_one])]
    conv_lhs => rw [hJ0]
    rw [← map_mul, ← map_smul]; congr 1; ext i j
    by_cases hij : i = j <;> simp [Dinv, hij, eigenvalueStream_def, div_eq_mul_inv, mul_assoc]
  have hprod : basicCouplingMatrix ξ t ^ k * basicHebbianMatrix ξ =
      conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ eigenvalueStream t (ev i) ^ k * ev i) := by
    rw [hJt, hJ0, ← map_pow, ← map_mul]; congr 1
    rw [Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]; rfl
  have hspec : ((basicCouplingMatrix ξ t).spectralMeasure (isHermitian_basicCouplingMatrix ξ t) :
      Measure ℝ) = ((basicHebbianMatrix ξ).spectralMeasure hH : Measure ℝ).map
        (eigenvalueStream t) := by
    simpa [basicCouplingMatrix_def, basicHebbianMatrix_def, hH] using
      spectralMeasure_dreamingCouplingMatrix hD ht ξ
  have hmeas_g : Measurable (fun lam : ℝ ↦ lam ^ (k + 1) / (1 + t * (1 - lam))) := by fun_prop
  rw [hprod, trace_conjStarAlgAut_diagonal, hspec,
    integral_map (measurable_eigenvalueStream t).aemeasurable hmeas_g.aestronglyMeasurable,
    Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hD.ne', one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd := hd_nn i
  have hinv := eigenvalueStreamInv_eigenvalueStream (t := t) (lam0 := ev i)
    (by linarith) (by positivity)
  rw [eigenvalueStreamInv_def] at hinv
  exact (congrArg (eigenvalueStream t (ev i) ^ k * ·) hinv.symm).trans
    (by rw [pow_succ, mul_div_assoc])

/-- Trace identity `empiricalStabilityMoment1 ξ t = (1 / P) Tr(J(t) J(0))`. -/
theorem empiricalStabilityMoment1_eq_trace {P N : ℕ} [NeZero N] (hP : 0 < P)
    (ξ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) :
    empiricalStabilityMoment1 ξ t =
      (1 / (P : ℝ)) * (basicCouplingMatrix ξ t * basicHebbianMatrix ξ).trace := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hP0 : (P : ℝ) ≠ 0 := (Nat.cast_pos.mpr hP).ne'
  rw [empiricalStabilityMoment1_def]
  simp only [neuronStability_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    basicHebbianMatrix_apply]
  have hsum : ∑ μ : Fin P, ∑ i : Fin N, ∑ j : Fin N,
        basicCouplingMatrix ξ t i j * ξ μ j * ξ μ i =
      ∑ i : Fin N, ∑ j : Fin N, basicCouplingMatrix ξ t i j * ∑ μ : Fin P, ξ μ j * ξ μ i := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : ∑ i : Fin N, ∑ j : Fin N,
        basicCouplingMatrix ξ t i j * ((1 / (N : ℝ)) * ∑ μ : Fin P, ξ μ j * ξ μ i) =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
        basicCouplingMatrix ξ t i j * ∑ μ : Fin P, ξ μ j * ξ μ i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, hrhs]; field_simp [hN0, hP0]

/-- Spectral-integral identity for the finite-`N` first stability moment. -/
theorem empiricalStabilityMoment1_eq_integral {P N : ℕ} [NeZero N] (hP : 0 < P)
    (ξ : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    empiricalStabilityMoment1 ξ t = ((N : ℝ) / (P : ℝ)) *
      ∫ lam, lam ^ 2 / (1 + t * (1 - lam)) ∂((basicCouplingMatrix ξ t).spectralMeasure
        (isHermitian_basicCouplingMatrix ξ t) : Measure ℝ) := by
  have hP0 : (P : ℝ) ≠ 0 := (Nat.cast_pos.mpr hP).ne'
  have htr := trace_pow_basicCoupling_mul_hebbian ξ ht 1
  simp only [pow_one] at htr
  rw [empiricalStabilityMoment1_eq_trace hP ξ t, htr]; field_simp [hP0]

/-- Trace identity `empiricalStabilityMoment2 ξ t = (1 / P) Tr(J(t)^2 J(0))` for binary spins. -/
theorem empiricalStabilityMoment2_eq_trace {P N : ℕ} [NeZero N] (hP : 0 < P)
    {ξ : Matrix (Fin P) (Fin N) ℝ} (hξ : ∀ μ, IsBinarySpin (ξ μ)) (t : ℝ) :
    empiricalStabilityMoment2 ξ t =
      (1 / (P : ℝ)) * (basicCouplingMatrix ξ t ^ 2 * basicHebbianMatrix ξ).trace := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hP0 : (P : ℝ) ≠ 0 := (Nat.cast_pos.mpr hP).ne'
  set J := basicCouplingMatrix ξ t
  have hJsymm : J.IsSymm := isSymm_basicCouplingMatrix ξ t
  rw [empiricalStabilityMoment2_def]
  have hlhs : ∑ μ : Fin P, ∑ i : Fin N, (neuronStability J (ξ μ) i) ^ 2 =
      ∑ μ : Fin P, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, J i j * J i k * ξ μ j * ξ μ k :=
    Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun i _ ↦
      neuronStability_sq_of_isBinarySpin J (hξ μ) i
  have htr : (J ^ 2 * basicHebbianMatrix ξ).trace = (1 / (N : ℝ)) *
      ∑ μ : Fin P, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, J i j * J i k * ξ μ j * ξ μ k := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, basicHebbianMatrix_apply]
    have h1 : ∑ j : Fin N, ∑ k : Fin N, (∑ i : Fin N, J j i * J i k) *
          ((1 / (N : ℝ)) * ∑ μ : Fin P, ξ μ k * ξ μ j) =
        (1 / (N : ℝ)) * ∑ j : Fin N, ∑ k : Fin N, ∑ i : Fin N, ∑ μ : Fin P,
          J i j * J i k * ξ μ j * ξ μ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, mul_comm (∑ i : Fin N, J j i * J i k) (1 / (N : ℝ)), mul_assoc]; congr 1
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [hJsymm.apply j i]; ring
    rw [h1]; congr 1
    rw [show ∑ j : Fin N, ∑ k : Fin N, ∑ i : Fin N, ∑ μ : Fin P, J i j * J i k * ξ μ j * ξ μ k =
        ∑ j : Fin N, ∑ i : Fin N, ∑ μ : Fin P, ∑ k : Fin N, J i j * J i k * ξ μ j * ξ μ k from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hlhs, htr]; field_simp [hN0, hP0]

/-- Spectral-integral identity for the finite-`N` second stability moment. -/
theorem empiricalStabilityMoment2_eq_integral {P N : ℕ} [NeZero N] (hP : 0 < P)
    {ξ : Matrix (Fin P) (Fin N) ℝ} (hξ : ∀ μ, IsBinarySpin (ξ μ)) {t : ℝ} (ht : 0 ≤ t) :
    empiricalStabilityMoment2 ξ t = ((N : ℝ) / (P : ℝ)) *
      ∫ lam, lam ^ 3 / (1 + t * (1 - lam)) ∂((basicCouplingMatrix ξ t).spectralMeasure
        (isHermitian_basicCouplingMatrix ξ t) : Measure ℝ) := by
  have hP0 : (P : ℝ) ≠ 0 := (Nat.cast_pos.mpr hP).ne'
  rw [empiricalStabilityMoment2_eq_trace hP hξ t, trace_pow_basicCoupling_mul_hebbian ξ ht 2]
  field_simp [hP0]

/-! ### Proposition 2: Thermodynamic-limit stability and attractiveness moments -/

/-- Thermodynamic-limit first moment `(1 / α) ∫ λ^2 / (1 + t (1 - λ)) dμ^t(λ)` of stability. -/
noncomputable def limitingStabilityMoment1 (α t : ℝ) : ℝ :=
  (1 / α) * ∫ lam, lam ^ 2 / (1 + t * (1 - lam)) ∂basicLimitingMeasure α t

/-- Definitional unfolding of `limitingStabilityMoment1`. -/
theorem limitingStabilityMoment1_def (α t : ℝ) : limitingStabilityMoment1 α t =
    (1 / α) * ∫ lam, lam ^ 2 / (1 + t * (1 - lam)) ∂basicLimitingMeasure α t := by rfl

/-- Thermodynamic-limit second moment `(1 / α) ∫ λ^3 / (1 + t (1 - λ)) dμ^t(λ)` of stability. -/
noncomputable def limitingStabilityMoment2 (α t : ℝ) : ℝ :=
  (1 / α) * ∫ lam, lam ^ 3 / (1 + t * (1 - lam)) ∂basicLimitingMeasure α t

/-- Definitional unfolding of `limitingStabilityMoment2`. -/
theorem limitingStabilityMoment2_def (α t : ℝ) : limitingStabilityMoment2 α t =
    (1 / α) * ∫ lam, lam ^ 3 / (1 + t * (1 - lam)) ∂basicLimitingMeasure α t := by rfl

private lemma tendsto_pnat_coe : Tendsto (fun N : ℕ+ ↦ (N : ℕ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 1, by positivity⟩, fun _ hN ↦ (le_max_left b 1).trans hN⟩

private lemma tendsto_inv_ratio_pnat {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α) :
    Tendsto (fun N : ℕ+ ↦ ((N : ℕ) : ℝ) / (P N : ℝ)) atTop (𝓝 (1 / α)) := by
  simpa [one_div] using (hTDL.tendsto_ratio.comp tendsto_pnat_coe).inv₀ hTDL.alpha_pos.ne'

/-- **Proposition 2, Part 1 (first moment).** Almost-sure convergence of
`empiricalStabilityMoment1` to `limitingStabilityMoment1 α t` in the thermodynamic limit. -/
theorem ae_tendsto_empiricalStabilityMoment1 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ+ ↦ empiricalStabilityMoment1 (patternSlice (ξ · ω) (P N) N) t)
      atTop (𝓝 (limitingStabilityMoment1 α t)) := by
  have hcont : ContinuousOn (fun lam : ℝ ↦ lam ^ 2 / (1 + t * (1 - lam)))
      {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)} :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun _ h ↦ h.2.ne'
  have hPpos : ∀ᶠ N : ℕ+ in atTop, 0 < P N := tendsto_pnat_coe.eventually hTDL.eventually_pos
  filter_upwards [ae_tendsto_integral_spectralMeasure_basicCouplingMatrix hTDL hξ ht hcont]
    with ω hω
  rw [limitingStabilityMoment1_def]
  exact ((tendsto_inv_ratio_pnat hTDL).mul hω).congr' <|
    hPpos.mono fun N hPN ↦ (empiricalStabilityMoment1_eq_integral hPN _ ht).symm

/-- **Proposition 2, Part 1 (second moment).** Almost-sure convergence of
`empiricalStabilityMoment2` to `limitingStabilityMoment2 α t` in the thermodynamic limit. -/
theorem ae_tendsto_empiricalStabilityMoment2 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ+ ↦ empiricalStabilityMoment2 (patternSlice (ξ · ω) (P N) N) t)
      atTop (𝓝 (limitingStabilityMoment2 α t)) := by
  have hcont : ContinuousOn (fun lam : ℝ ↦ lam ^ 3 / (1 + t * (1 - lam)))
      {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)} :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun _ h ↦ h.2.ne'
  have hPpos : ∀ᶠ N : ℕ+ in atTop, 0 < P N := tendsto_pnat_coe.eventually hTDL.eventually_pos
  have hspin : ∀ᵐ ω ∂ν, ∀ N : ℕ+, ∀ μ : Fin (P N),
      IsBinarySpin (patternSlice (ξ · ω) (P N) N μ) :=
    ae_all_iff.mpr fun N ↦ ae_isBinarySpin_patternSlice (P N) N hξ
  filter_upwards [ae_tendsto_integral_spectralMeasure_basicCouplingMatrix hTDL hξ ht hcont, hspin]
    with ω hω hω_spin
  rw [limitingStabilityMoment2_def]
  exact ((tendsto_inv_ratio_pnat hTDL).mul hω).congr' <|
    hPpos.mono fun N hPN ↦ (empiricalStabilityMoment2_eq_integral hPN (hω_spin N) ht).symm

/-- Noise-averaged empirical first moment `p * empiricalStabilityMoment1 ξ t` of attractiveness. -/
noncomputable def empiricalAttractivenessMoment1 {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ)
    (t p : ℝ) : ℝ := p * empiricalStabilityMoment1 ξ t

/-- Definitional unfolding of `empiricalAttractivenessMoment1`. -/
theorem empiricalAttractivenessMoment1_def {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) (t p : ℝ) :
    empiricalAttractivenessMoment1 ξ t p = p * empiricalStabilityMoment1 ξ t := by rfl

/-- At `p = 1`, `empiricalAttractivenessMoment1` coincides with `empiricalStabilityMoment1`. -/
@[simp] theorem empiricalAttractivenessMoment1_one {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ)
    (t : ℝ) : empiricalAttractivenessMoment1 ξ t 1 = empiricalStabilityMoment1 ξ t := by
  simp [empiricalAttractivenessMoment1_def]

/-- Exact noise expectation of the empirical first attractiveness moment under `Rad(p)`. -/
theorem integral_noisyAttractiveness_moment1 {Ω' : Type*} [MeasurableSpace Ω'] {ν' : Measure Ω'}
    {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) {η : Fin N → Ω' → ℝ} {p : ℝ}
    (hη : IsIIDBiasedRademacher η p ν') :
    ∫ ω', ((1 / ((N : ℝ) * (P : ℝ))) * ∑ μ : Fin P, ∑ i : Fin N,
        noisyAttractiveness (basicCouplingMatrix ξ t) (ξ μ) (fun j ↦ η j ω') i) ∂ν' =
      p * empiricalStabilityMoment1 ξ t := by
  obtain ⟨hp, _, hlaw⟩ := isIIDBiasedRademacher_iff.mp hη
  have hint_η : ∀ j : Fin N, Integrable (η j) ν' :=
    fun j ↦ integrable_of_hasLaw_biasedRademacherMeasure (hlaw j)
  have hmean_η : ∀ j : Fin N, ∫ ω', η j ω' ∂ν' = p :=
    fun j ↦ integral_of_hasLaw_biasedRademacherMeasure hp (hlaw j)
  set J := basicCouplingMatrix ξ t
  have hint_attr : ∀ (μ : Fin P) (i : Fin N),
      Integrable (fun ω' ↦ noisyAttractiveness J (ξ μ) (fun j ↦ η j ω') i) ν' := fun μ i ↦ by
    simp_rw [noisyAttractiveness_def]
    exact integrable_sum_finset _ fun j _ ↦
      ((hint_η j).const_mul (J i j * ξ μ j)).mul_const (ξ μ i)
  have heval_attr : ∀ (μ : Fin P) (i : Fin N),
      ∫ ω', noisyAttractiveness J (ξ μ) (fun j ↦ η j ω') i ∂ν' =
        p * neuronStability J (ξ μ) i := fun μ i ↦ by
    simp_rw [noisyAttractiveness_def, show ∀ (j : Fin N) (ω' : Ω'),
      J i j * ξ μ j * η j ω' * ξ μ i = (J i j * ξ μ j * ξ μ i) * η j ω' from fun _ _ ↦ by ring]
    rw [integral_sum_finset _ fun j _ ↦ (hint_η j).const_mul _]
    simp_rw [integral_const_mul, hmean_η, neuronStability_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [integral_const_mul,
    integral_sum_finset _ fun μ _ ↦ integrable_sum_finset _ fun i _ ↦ hint_attr μ i]
  simp_rw [integral_sum_finset _ fun i _ ↦ hint_attr _ i, heval_attr, ← Finset.mul_sum,
    empiricalStabilityMoment1_def]
  ring

private lemma integral_mul_iidBiasedRademacher {Ω' : Type*} [MeasurableSpace Ω'] {ν' : Measure Ω'}
    [IsProbabilityMeasure ν'] {N : ℕ} {η : Fin N → Ω' → ℝ} {p : ℝ}
    (hη : IsIIDBiasedRademacher η p ν') (j k : Fin N) :
    Integrable (fun ω' ↦ η j ω' * η k ω') ν' ∧
      ∫ ω', η j ω' * η k ω' ∂ν' = (1 - p ^ 2) * (if j = k then 1 else 0) + p ^ 2 := by
  obtain ⟨hp, hind, hlaw⟩ := isIIDBiasedRademacher_iff.mp hη
  have hae_abs : ∀ m : Fin N, ∀ᵐ ω' ∂ν', |η m ω'| = 1 :=
    fun m ↦ ae_abs_eq_one_of_hasLaw_biasedRademacherMeasure (hlaw m)
  refine ⟨Integrable.mono' (integrable_const (1 : ℝ))
    ((hlaw j).aemeasurable.aestronglyMeasurable.mul (hlaw k).aemeasurable.aestronglyMeasurable) ?_,
    ?_⟩
  · filter_upwards [hae_abs j, hae_abs k] with _ hj hk
    rw [Real.norm_eq_abs, abs_mul, hj, hk, mul_one]
  · by_cases hjk : j = k
    · subst hjk
      have hae_sq : (fun ω' ↦ η j ω' * η j ω') =ᵐ[ν'] fun _ ↦ (1 : ℝ) := by
        filter_upwards [ae_sq_eq_one_of_hasLaw_biasedRademacherMeasure (hlaw j)] with _ h
        simpa [sq] using h
      rw [integral_congr_ae hae_sq, integral_const, probReal_univ, one_smul]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, mul_zero, zero_add,
        (hind.indepFun hjk).integral_fun_mul_eq_mul_integral
          (hlaw j).aemeasurable.aestronglyMeasurable (hlaw k).aemeasurable.aestronglyMeasurable,
        integral_of_hasLaw_biasedRademacherMeasure hp (hlaw j),
        integral_of_hasLaw_biasedRademacherMeasure hp (hlaw k), sq]

/-- Exact noise expectation of the empirical second attractiveness moment (`0 < P`). -/
theorem integral_noisyAttractiveness_moment2 {Ω' : Type*} [MeasurableSpace Ω'] {ν' : Measure Ω'}
    [IsProbabilityMeasure ν'] {P N : ℕ} (hP : 0 < P) {ξ : Matrix (Fin P) (Fin N) ℝ}
    (hξ : ∀ μ, IsBinarySpin (ξ μ)) (t : ℝ) {η : Fin N → Ω' → ℝ} {p : ℝ}
    (hη : IsIIDBiasedRademacher η p ν') :
    ∫ ω', ((1 / ((N : ℝ) * (P : ℝ))) * ∑ μ : Fin P, ∑ i : Fin N,
        (noisyAttractiveness (basicCouplingMatrix ξ t) (ξ μ) (fun j ↦ η j ω') i) ^ 2) ∂ν' =
      (1 - p ^ 2) * ((1 / (N : ℝ)) * (basicCouplingMatrix ξ t ^ 2).trace) +
        p ^ 2 * empiricalStabilityMoment2 ξ t := by
  have hP0 : (P : ℝ) ≠ 0 := (Nat.cast_pos.mpr hP).ne'
  set J := basicCouplingMatrix ξ t
  have hsq_expand : ∀ (μ : Fin P) (i : Fin N) (ω' : Ω'),
      (noisyAttractiveness J (ξ μ) (fun j ↦ η j ω') i) ^ 2 =
        ∑ j : Fin N, ∑ k : Fin N, (J i j * J i k * ξ μ j * ξ μ k) * (η j ω' * η k ω') := by
    intro μ i ω'
    rw [noisyAttractiveness_def, ← Finset.sum_mul, mul_pow, (hξ μ).sq_eq_one i, mul_one, sq,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_sq : ∀ (μ : Fin P) (i : Fin N),
      Integrable (fun ω' ↦ (noisyAttractiveness J (ξ μ) (fun j ↦ η j ω') i) ^ 2) ν' := fun μ i ↦ by
    simp_rw [hsq_expand μ i]
    exact integrable_sum_finset _ fun j _ ↦ integrable_sum_finset _ fun k _ ↦
      (integral_mul_iidBiasedRademacher hη j k).1.const_mul _
  have heval_sq : ∀ (μ : Fin P) (i : Fin N),
      ∫ ω', (noisyAttractiveness J (ξ μ) (fun j ↦ η j ω') i) ^ 2 ∂ν' =
        (1 - p ^ 2) * (∑ j : Fin N, (J i j) ^ 2) + p ^ 2 * (neuronStability J (ξ μ) i) ^ 2 := by
    intro μ i; simp_rw [hsq_expand μ i]
    rw [integral_sum_finset _ fun j _ ↦ integrable_sum_finset _ fun k _ ↦
      (integral_mul_iidBiasedRademacher hη j k).1.const_mul _,
      neuronStability_sq_of_isBinarySpin J (hξ μ) i]
    have hinner : ∀ j : Fin N,
        ∫ ω', (∑ k : Fin N, (J i j * J i k * ξ μ j * ξ μ k) * (η j ω' * η k ω')) ∂ν' =
          (1 - p ^ 2) * (J i j) ^ 2 + p ^ 2 * ∑ k : Fin N, J i j * J i k * ξ μ j * ξ μ k := by
      intro j
      rw [integral_sum_finset _ fun k _ ↦ (integral_mul_iidBiasedRademacher hη j k).1.const_mul _]
      simp_rw [integral_const_mul, (integral_mul_iidBiasedRademacher hη j _).2]
      have hsplit : ∀ k : Fin N, (J i j * J i k * ξ μ j * ξ μ k) *
            ((1 - p ^ 2) * (if j = k then 1 else 0) + p ^ 2) =
          (1 - p ^ 2) * (if j = k then J i j * J i k * ξ μ j * ξ μ k else 0) +
            p ^ 2 * (J i j * J i k * ξ μ j * ξ μ k) := fun k ↦ by split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      congr 2; linear_combination (J i j) ^ 2 * (hξ μ).sq_eq_one j
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [integral_const_mul,
    integral_sum_finset _ fun μ _ ↦ integrable_sum_finset _ fun i _ ↦ hint_sq μ i]
  simp_rw [integral_sum_finset _ fun i _ ↦ hint_sq _ i, heval_sq, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [empiricalStabilityMoment2_def, trace_sq_of_isSymm (isSymm_basicCouplingMatrix ξ t)]
  by_cases hN : N = 0
  · subst hN; simp
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    dsimp only [J]; field_simp [hN0, hP0]

/-- Thermodynamic-limit first moment `(p / α) ∫ λ^2 / (1 + t (1 - λ)) dμ^t(λ)` of attractiveness. -/
noncomputable def limitingAttractivenessMoment1 (α t p : ℝ) : ℝ :=
  (p / α) * ∫ lam, lam ^ 2 / (1 + t * (1 - lam)) ∂basicLimitingMeasure α t

/-- Definitional unfolding of `limitingAttractivenessMoment1`. -/
theorem limitingAttractivenessMoment1_def (α t p : ℝ) : limitingAttractivenessMoment1 α t p =
    (p / α) * ∫ lam, lam ^ 2 / (1 + t * (1 - lam)) ∂basicLimitingMeasure α t := by rfl

/-- At `p = 1`, `limitingAttractivenessMoment1` coincides with `limitingStabilityMoment1`. -/
@[simp] theorem limitingAttractivenessMoment1_one (α t : ℝ) :
    limitingAttractivenessMoment1 α t 1 = limitingStabilityMoment1 α t := by
  simp [limitingAttractivenessMoment1_def, limitingStabilityMoment1_def]

/-- Thermodynamic-limit second moment of pattern attractiveness. -/
noncomputable def limitingAttractivenessMoment2 (α t p : ℝ) : ℝ :=
  (1 - p ^ 2) * ∫ lam, lam ^ 2 ∂basicLimitingMeasure α t +
    (p ^ 2 / α) * ∫ lam, lam ^ 3 / (1 + t * (1 - lam)) ∂basicLimitingMeasure α t

/-- Definitional unfolding of `limitingAttractivenessMoment2`. -/
theorem limitingAttractivenessMoment2_def (α t p : ℝ) : limitingAttractivenessMoment2 α t p =
    (1 - p ^ 2) * ∫ lam, lam ^ 2 ∂basicLimitingMeasure α t +
      (p ^ 2 / α) * ∫ lam, lam ^ 3 / (1 + t * (1 - lam)) ∂basicLimitingMeasure α t := by rfl

/-- At `p = 1`, `limitingAttractivenessMoment2` coincides with `limitingStabilityMoment2`. -/
@[simp] theorem limitingAttractivenessMoment2_one (α t : ℝ) :
    limitingAttractivenessMoment2 α t 1 = limitingStabilityMoment2 α t := by
  simp [limitingAttractivenessMoment2_def, limitingStabilityMoment2_def]

private lemma ae_tendsto_normalized_trace_sq_basicCouplingMatrix {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ+ ↦ (1 / ((N : ℕ) : ℝ)) *
        (basicCouplingMatrix (patternSlice (ξ · ω) (P N) N) t ^ 2).trace)
      atTop (𝓝 (∫ lam, lam ^ 2 ∂basicLimitingMeasure α t)) := by
  have hcont : ContinuousOn (fun lam : ℝ ↦ lam ^ 2)
      {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)} := by fun_prop
  filter_upwards [ae_tendsto_integral_spectralMeasure_basicCouplingMatrix hTDL hξ ht hcont]
    with ω hω
  refine hω.congr fun N ↦ ?_
  simpa [Fintype.card_fin, one_div] using Matrix.integral_pow_spectralMeasure
    (basicCouplingMatrix (patternSlice (ξ · ω) (P N) N) t) (isHermitian_basicCouplingMatrix _ t) 2

private lemma isIIDBiasedRademacher_fin_prefix {Ω' : Type*} [MeasurableSpace Ω'] {ν' : Measure Ω'}
    {η : ℕ → Ω' → ℝ} {p : ℝ} (hη : IsIIDBiasedRademacher η p ν') (N : ℕ) :
    IsIIDBiasedRademacher (fun j : Fin N ↦ η j.val) p ν' := by
  obtain ⟨hp, hind, hlaw⟩ := isIIDBiasedRademacher_iff.mp hη
  exact isIIDBiasedRademacher_iff.mpr ⟨hp, hind.precomp Fin.val_injective, fun j ↦ hlaw j.val⟩

/-- **Proposition 2, Part 2 (first moment).** Almost-sure convergence of the noise-averaged
finite-`N` first attractiveness moment to `limitingAttractivenessMoment1 α t p`. -/
theorem ae_tendsto_empiricalAttractivenessMoment1 {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {ν : Measure Ω} {ν' : Measure Ω'} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α) {ξ : ℕ × ℕ → Ω → ℝ}
    (hξ : IsIIDStandardRademacher ξ ν) {η : ℕ → Ω' → ℝ} {p : ℝ}
    (hη : IsIIDBiasedRademacher η p ν') {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ+ ↦ ∫ ω', ((1 / (((N : ℕ) : ℝ) * (P N : ℝ))) * ∑ μ : Fin (P N), ∑ i : Fin N,
          noisyAttractiveness (basicCouplingMatrix (patternSlice (ξ · ω) (P N) N) t)
            (patternSlice (ξ · ω) (P N) N μ) (fun j ↦ η j.val ω') i) ∂ν')
      atTop (𝓝 (limitingAttractivenessMoment1 α t p)) := by
  filter_upwards [ae_tendsto_empiricalStabilityMoment1 hTDL hξ ht] with ω hω
  rw [show limitingAttractivenessMoment1 α t p = p * limitingStabilityMoment1 α t by
    rw [limitingStabilityMoment1_def, limitingAttractivenessMoment1_def]; ring]
  exact (hω.const_mul p).congr fun N ↦
    (integral_noisyAttractiveness_moment1 _ t (isIIDBiasedRademacher_fin_prefix hη N)).symm

/-- **Proposition 2, Part 2 (second moment).** Almost-sure convergence of the noise-averaged
finite-`N` second attractiveness moment to `limitingAttractivenessMoment2 α t p`. -/
theorem ae_tendsto_empiricalAttractivenessMoment2 {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {ν : Measure Ω} {ν' : Measure Ω'} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) {η : ℕ → Ω' → ℝ} {p : ℝ}
    (hη : IsIIDBiasedRademacher η p ν') {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ+ ↦ ∫ ω', ((1 / (((N : ℕ) : ℝ) * (P N : ℝ))) * ∑ μ : Fin (P N), ∑ i : Fin N,
          (noisyAttractiveness (basicCouplingMatrix (patternSlice (ξ · ω) (P N) N) t)
            (patternSlice (ξ · ω) (P N) N μ) (fun j ↦ η j.val ω') i) ^ 2) ∂ν')
      atTop (𝓝 (limitingAttractivenessMoment2 α t p)) := by
  have hPpos : ∀ᶠ N : ℕ+ in atTop, 0 < P N := tendsto_pnat_coe.eventually hTDL.eventually_pos
  have hspin : ∀ᵐ ω ∂ν, ∀ N : ℕ+, ∀ μ : Fin (P N),
      IsBinarySpin (patternSlice (ξ · ω) (P N) N μ) :=
    ae_all_iff.mpr fun N ↦ ae_isBinarySpin_patternSlice (P N) N hξ
  filter_upwards [ae_tendsto_normalized_trace_sq_basicCouplingMatrix hTDL hξ ht,
    ae_tendsto_empiricalStabilityMoment2 hTDL hξ ht, hspin] with ω htr hstab hω_spin
  rw [show limitingAttractivenessMoment2 α t p =
      (1 - p ^ 2) * ∫ lam, lam ^ 2 ∂basicLimitingMeasure α t +
        p ^ 2 * limitingStabilityMoment2 α t by
    rw [limitingStabilityMoment2_def, limitingAttractivenessMoment2_def]; ring]
  refine ((htr.const_mul (1 - p ^ 2)).add (hstab.const_mul (p ^ 2))).congr' ?_
  filter_upwards [hPpos] with N hPN
  exact (integral_noisyAttractiveness_moment2 hPN (hω_spin N) t
    (isIIDBiasedRademacher_fin_prefix hη N)).symm

/-! ### Remark 7, Hopfield `t = 0` exact values, and large-dreaming `t ≫ 1` asymptotics -/

/-- Decomposition of integrals against `basicLimitingMeasure α t` (`0 ≤ α ≤ 1`). -/
theorem integral_basicLimitingMeasure {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable (fun x ↦ f (eigenvalueStream t x))
      (ProbabilityTheory.marchenkoPasturMeasure α)) :
    ∫ lam, f lam ∂basicLimitingMeasure α t = (1 - α) * f 0 +
      α * ∫ x, f (eigenvalueStream t x) ∂ProbabilityTheory.marchenkoPasturMeasure α := by
  have hbulk_eq : dreamingBulkMeasure α 1 0 t =
      (ProbabilityTheory.marchenkoPasturMeasure α).map (eigenvalueStream t) := by
    rw [dreamingBulkMeasure_def, shiftedMPMeasure_one_zero]
  have hint_bulk : Integrable f (dreamingBulkMeasure α 1 0 t) := by
    rw [hbulk_eq]; exact (integrable_map_measure hf_meas.aestronglyMeasurable
      (measurable_eigenvalueStream t).aemeasurable).mpr hf_int
  rw [basicLimitingMeasure_def, limitingDreamingMeasure_eq_peak_add_bulk,
    eigenvalueStream_zero_right,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)
      (hint_bulk.smul_measure ENNReal.ofReal_lt_top.ne),
    integral_smul_measure, integral_smul_measure, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0, hbulk_eq,
    integral_map (measurable_eigenvalueStream t).aemeasurable hf_meas.aestronglyMeasurable]

private lemma integrable_mp_of_le_on_Icc {α : ℝ} (hα0 : 0 ≤ α) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (C : ℝ)
    (hbd : ∀ x ∈ Set.Icc 0 (marchenkoPasturUpperEdge α), |g x| ≤ C) :
    Integrable g (ProbabilityTheory.marchenkoPasturMeasure α) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.marchenkoPasturMeasure α) :=
    isProbabilityMeasure_marchenkoPasturMeasure hα0
  refine Integrable.mono' (integrable_const C) hg_meas.aestronglyMeasurable ?_
  filter_upwards [ae_mem_Icc_marchenkoPasturMeasure α] with x hx
  simpa [Real.norm_eq_abs] using hbd x hx

/-- Marchenko–Pastur integral form of `∫ λ^2 dμ^t(λ)` (`0 ≤ α ≤ 1`, `0 ≤ t`). -/
theorem integral_sq_basicLimitingMeasure {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    ∫ lam, lam ^ 2 ∂basicLimitingMeasure α t = α *
      ∫ x, ((1 + t) * x / (1 + t * x)) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure α := by
  have hint : Integrable (fun x ↦ (eigenvalueStream t x) ^ 2)
      (ProbabilityTheory.marchenkoPasturMeasure α) :=
    integrable_mp_of_le_on_Icc hα0 (by fun_prop) ((1 + t) ^ 2 * marchenkoPasturUpperEdge α ^ 2)
      fun x ⟨hx0, hxb⟩ ↦ by
        rw [eigenvalueStream_def, abs_of_nonneg (sq_nonneg _), div_pow]
        have hnum : ((1 + t) * x) ^ 2 ≤ (1 + t) ^ 2 * marchenkoPasturUpperEdge α ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxb 2) (sq_nonneg _)
        exact (div_le_self (by positivity) (by nlinarith [mul_nonneg ht hx0])).trans hnum
  rw [integral_basicLimitingMeasure hα0 hα1 (by fun_prop) hint]
  simp [eigenvalueStream_def]

/-- **Remark 7 (first moment).** Marchenko–Pastur integral form of `limitingStabilityMoment1`. -/
theorem limitingStabilityMoment1_eq_mp {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    limitingStabilityMoment1 α t =
      ∫ x, (1 + t) * x ^ 2 / (1 + t * x) ∂ProbabilityTheory.marchenkoPasturMeasure α := by
  set f : ℝ → ℝ := fun lam ↦ lam ^ 2 / (1 + t * (1 - lam))
  have hae_eq : (fun x ↦ f (eigenvalueStream t x)) =ᵐ[ProbabilityTheory.marchenkoPasturMeasure α]
      fun x ↦ (1 + t) * x ^ 2 / (1 + t * x) := by
    filter_upwards [ae_mem_Icc_marchenkoPasturMeasure α] with x ⟨hx0, _⟩
    have hdx : 0 < 1 + t * x := by positivity
    have ht1 : 0 < 1 + t := by positivity
    dsimp [f]; rw [one_add_mul_one_sub_eigenvalueStream ht hx0, eigenvalueStream_def]
    field_simp [hdx.ne', ht1.ne']
  have hint_rhs : Integrable (fun x ↦ (1 + t) * x ^ 2 / (1 + t * x))
      (ProbabilityTheory.marchenkoPasturMeasure α) :=
    integrable_mp_of_le_on_Icc hα0.le (by fun_prop) ((1 + t) * marchenkoPasturUpperEdge α ^ 2)
      fun x ⟨hx0, hxb⟩ ↦ by
        have hnn : 0 ≤ (1 + t) * x ^ 2 := by positivity
        rw [abs_of_nonneg (div_nonneg hnn (by positivity))]
        exact (div_le_self hnn (le_add_of_nonneg_right (mul_nonneg ht hx0))).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxb 2) (by positivity))
  rw [limitingStabilityMoment1_def,
    integral_basicLimitingMeasure hα0.le hα1 (by fun_prop) (hint_rhs.congr hae_eq.symm),
    show f 0 = 0 by simp [f], mul_zero, zero_add, integral_congr_ae hae_eq,
    ← mul_assoc, one_div_mul_cancel hα0.ne', one_mul]

/-- **Remark 7 (second moment).** Marchenko–Pastur integral form of `limitingStabilityMoment2`. -/
theorem limitingStabilityMoment2_eq_mp {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    limitingStabilityMoment2 α t =
      ∫ x, (1 + t) ^ 2 * x ^ 3 / (1 + t * x) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure α := by
  set f : ℝ → ℝ := fun lam ↦ lam ^ 3 / (1 + t * (1 - lam))
  have hae_eq : (fun x ↦ f (eigenvalueStream t x)) =ᵐ[ProbabilityTheory.marchenkoPasturMeasure α]
      fun x ↦ (1 + t) ^ 2 * x ^ 3 / (1 + t * x) ^ 2 := by
    filter_upwards [ae_mem_Icc_marchenkoPasturMeasure α] with x ⟨hx0, _⟩
    have hdx : 0 < 1 + t * x := by positivity
    have ht1 : 0 < 1 + t := by positivity
    dsimp [f]; rw [one_add_mul_one_sub_eigenvalueStream ht hx0, eigenvalueStream_def]
    field_simp [hdx.ne', ht1.ne']
  have hint_rhs : Integrable (fun x ↦ (1 + t) ^ 2 * x ^ 3 / (1 + t * x) ^ 2)
      (ProbabilityTheory.marchenkoPasturMeasure α) :=
    integrable_mp_of_le_on_Icc hα0.le (by fun_prop)
      ((1 + t) ^ 2 * marchenkoPasturUpperEdge α ^ 3) fun x ⟨hx0, hxb⟩ ↦ by
        have hnn : 0 ≤ (1 + t) ^ 2 * x ^ 3 := by positivity
        rw [abs_of_nonneg (div_nonneg hnn (by positivity))]
        exact (div_le_self hnn (by nlinarith [mul_nonneg ht hx0])).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxb 3) (by positivity))
  rw [limitingStabilityMoment2_def,
    integral_basicLimitingMeasure hα0.le hα1 (by fun_prop) (hint_rhs.congr hae_eq.symm),
    show f 0 = 0 by simp [f], mul_zero, zero_add, integral_congr_ae hae_eq,
    ← mul_assoc, one_div_mul_cancel hα0.ne', one_mul]

/-- Hopfield (`t = 0`) first stability moment `μ₁ = 1 + α` for `0 < α ≤ 1`. -/
theorem limitingStabilityMoment1_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    limitingStabilityMoment1 α 0 = 1 + α := by
  rw [limitingStabilityMoment1_eq_mp hα0 hα1 le_rfl]
  simpa using integral_sq_marchenkoPasturMeasure hα0.le

/-- Hopfield (`t = 0`) second stability moment `μ₂ = α^2 + 3 α + 1` for `0 < α ≤ 1`. -/
theorem limitingStabilityMoment2_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    limitingStabilityMoment2 α 0 = α ^ 2 + 3 * α + 1 := by
  rw [limitingStabilityMoment2_eq_mp hα0 hα1 le_rfl]
  simpa using integral_cube_marchenkoPasturMeasure hα0.le

/-- Hopfield (`t = 0`) Gaussian-approximation one-step Mattis magnetization. -/
theorem hopfield_stability_magnetization_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    TauCeti.Real.erf (limitingStabilityMoment1 α 0 /
        Real.sqrt (2 * (limitingStabilityMoment2 α 0 - limitingStabilityMoment1 α 0 ^ 2))) =
      TauCeti.Real.erf ((1 + α) / Real.sqrt (2 * α)) := by
  rw [limitingStabilityMoment1_zero hα0 hα1, limitingStabilityMoment2_zero hα0 hα1]
  exact congrArg TauCeti.Real.erf (congrArg ((1 + α) / Real.sqrt ·) (by ring))

private lemma ae_mem_Icc_edges_marchenkoPasturMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ x ∂ProbabilityTheory.marchenkoPasturMeasure α,
      x ∈ Set.Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) := by
  rw [ae_iff]
  change ProbabilityTheory.marchenkoPasturMeasure α
    (Set.Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α))ᶜ = 0
  rw [marchenkoPasturMeasure_of_pos hα0,
    max_eq_left (sub_nonpos.mpr ((one_le_inv₀ hα0).mpr hα1)), ENNReal.ofReal_zero, zero_smul,
    zero_add, withDensity_apply _ isClosed_Icc.measurableSet.compl]
  refine (setLIntegral_eq_zero_iff isClosed_Icc.measurableSet.compl
    (measurable_marchenkoPasturDensity α).ennreal_ofReal).mpr (ae_of_all _ fun x hx ↦ ?_)
  rw [marchenkoPasturDensity_of_notMem_Ioo fun hmem ↦ hx ⟨hmem.1.le, hmem.2.le⟩,
    ENNReal.ofReal_zero]

private lemma marchenkoPasturLowerEdge_pos_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < marchenkoPasturLowerEdge α := by
  rw [marchenkoPasturLowerEdge_def]
  exact sq_pos_of_pos (sub_pos.mpr (by simpa using Real.sqrt_lt_sqrt hα0.le hα1))

private lemma norm_zpow_neg_three {t : ℝ} (ht0 : 0 < t) : ‖t ^ (-3 : ℤ)‖ = (t ^ 3)⁻¹ := by
  rw [zpow_neg, zpow_ofNat, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht0 3))]

private lemma integral_linear_add_inv_mp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (c₀ c₁ c₂ : ℝ) :
    Integrable (fun x ↦ c₀ + c₁ * x + c₂ * x⁻¹) (ProbabilityTheory.marchenkoPasturMeasure α) ∧
      ∫ x, (c₀ + c₁ * x + c₂ * x⁻¹) ∂ProbabilityTheory.marchenkoPasturMeasure α =
        c₀ + c₁ + c₂ * (1 - α)⁻¹ := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.marchenkoPasturMeasure α) :=
    isProbabilityMeasure_marchenkoPasturMeasure hα0.le
  set μ := ProbabilityTheory.marchenkoPasturMeasure α
  have h0 : Integrable (fun _ : ℝ ↦ c₀) μ := integrable_const c₀
  have h1 : Integrable (fun x : ℝ ↦ c₁ * x) μ :=
    (integrable_id_marchenkoPasturMeasure α).const_mul c₁
  have h2 : Integrable (fun x : ℝ ↦ c₂ * x⁻¹) μ :=
    (integrable_inv_marchenkoPasturMeasure hα1).const_mul c₂
  refine ⟨(h0.add h1).add h2, ?_⟩
  rw [integral_add (f := fun x ↦ c₀ + c₁ * x) (g := fun x ↦ c₂ * x⁻¹) (h0.add h1) h2,
    integral_add (f := fun _ ↦ c₀) (g := fun x ↦ c₁ * x) h0 h1,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_id_marchenkoPasturMeasure hα0.le, integral_inv_marchenkoPasturMeasure hα0.le hα1,
    mul_one]

/-- Large-dreaming (`t → ∞`) asymptotic expansion of `limitingStabilityMoment1` (`0 < α < 1`). -/
theorem isBigO_limitingStabilityMoment1_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun t : ℝ ↦ limitingStabilityMoment1 α t - (1 - α / ((α - 1) * t ^ 2))) =O[atTop]
      (fun t : ℝ ↦ t ^ (-3 : ℤ)) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.marchenkoPasturMeasure α) :=
    isProbabilityMeasure_marchenkoPasturMeasure hα0.le
  set μ := ProbabilityTheory.marchenkoPasturMeasure α
  set a := marchenkoPasturLowerEdge α; set b := marchenkoPasturUpperEdge α
  have ha : 0 < a := marchenkoPasturLowerEdge_pos_of_lt_one hα0 hα1
  have hb : 0 ≤ b := (ha.trans_le (marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge α)).le
  refine IsBigO.of_bound ((b + 1) / a ^ 2) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  obtain ⟨hint_poly, hmain_raw⟩ := integral_linear_add_inv_mp hα0 hα1
    (-1 / t - 1 / t ^ 2) (1 + 1 / t) (1 / t ^ 2)
  have hmain : ∫ x, (-1 / t - 1 / t ^ 2 + (1 + 1 / t) * x + (1 / t ^ 2) * x⁻¹) ∂μ =
      1 - α / ((α - 1) * t ^ 2) :=
    hmain_raw.trans (by field_simp [ht0.ne', (sub_pos.mpr hα1).ne', sub_ne_zero.mpr hα1.ne]; ring)
  have hae_rem : (fun x ↦ (1 + t) * x ^ 2 / (1 + t * x) -
      (-1 / t - 1 / t ^ 2 + (1 + 1 / t) * x + (1 / t ^ 2) * x⁻¹)) =ᵐ[μ]
      fun x ↦ (x - 1) / (t ^ 2 * x * (1 + t * x)) := by
    filter_upwards [ae_mem_Icc_edges_marchenkoPasturMeasure hα0 hα1.le] with x ⟨hxa, _⟩
    have hx0 : 0 < x := ha.trans_le hxa
    have hdx : 0 < 1 + t * x := by positivity
    field_simp [ht0.ne', hx0.ne', hdx.ne']; ring
  have hint_mp : Integrable (fun x ↦ (1 + t) * x ^ 2 / (1 + t * x)) μ :=
    integrable_mp_of_le_on_Icc hα0.le (by fun_prop) ((1 + t) * b ^ 2) fun x ⟨hx0, hxb⟩ ↦ by
      have hnn : 0 ≤ (1 + t) * x ^ 2 := by positivity
      rw [abs_of_nonneg (div_nonneg hnn (by positivity))]
      exact (div_le_self hnn (le_add_of_nonneg_right (mul_nonneg ht0.le hx0))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxb 2) (by positivity))
  rw [limitingStabilityMoment1_eq_mp hα0 hα1.le ht0.le, ← hmain,
    ← integral_sub hint_mp hint_poly, integral_congr_ae hae_rem, norm_zpow_neg_three ht0]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hae_bd : ∀ᵐ x ∂μ, ‖(x - 1) / (t ^ 2 * x * (1 + t * x))‖ ≤
      ((b + 1) / a ^ 2) * (t ^ 3)⁻¹ := by
    filter_upwards [ae_mem_Icc_edges_marchenkoPasturMeasure hα0 hα1.le] with x ⟨hxa, hxb⟩
    have hx0 : 0 < x := ha.trans_le hxa
    have hnum : |x - 1| ≤ b + 1 := by rw [abs_le]; constructor <;> linarith
    have hden_lo : a ^ 2 * t ^ 3 ≤ t ^ 2 * x * (1 + t * x) :=
      (by ring : a ^ 2 * t ^ 3 = (t ^ 2 * a) * (t * a)).trans_le <|
        mul_le_mul (mul_le_mul_of_nonneg_left hxa (sq_nonneg t)) (by nlinarith)
          (by positivity) (by positivity)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ 2 * x * (1 + t * x))]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden_lo).trans_eq
      (by field_simp [ha.ne', ht0.ne'])
  simpa using integral_mono_ae (hint_mp.sub hint_poly |>.congr hae_rem |>.norm)
    (integrable_const _) hae_bd

/-- Large-dreaming (`t → ∞`) asymptotic expansion of `limitingStabilityMoment2` (`0 < α < 1`). -/
theorem isBigO_limitingStabilityMoment2_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun t : ℝ ↦ limitingStabilityMoment2 α t - (1 - 3 * α / ((α - 1) * t ^ 2))) =O[atTop]
      (fun t : ℝ ↦ t ^ (-3 : ℤ)) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.marchenkoPasturMeasure α) :=
    isProbabilityMeasure_marchenkoPasturMeasure hα0.le
  set μ := ProbabilityTheory.marchenkoPasturMeasure α
  set a := marchenkoPasturLowerEdge α; set b := marchenkoPasturUpperEdge α
  have ha : 0 < a := marchenkoPasturLowerEdge_pos_of_lt_one hα0 hα1
  have hb : 0 ≤ b := (ha.trans_le (marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge α)).le
  set Knum := 2 * b ^ 3 + 6 * b ^ 2 + 4 * b + (b ^ 2 + 4 * b + 3)
  refine IsBigO.of_bound (Knum / a ^ 3) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  obtain ⟨hint_poly, hmain_raw⟩ := integral_linear_add_inv_mp hα0 hα1
    (-2 / t - 4 / t ^ 2) (1 + 2 / t + 1 / t ^ 2) (3 / t ^ 2)
  have hmain : ∫ x, (-2 / t - 4 / t ^ 2 + (1 + 2 / t + 1 / t ^ 2) * x + (3 / t ^ 2) * x⁻¹) ∂μ =
      1 - 3 * α / ((α - 1) * t ^ 2) :=
    hmain_raw.trans (by field_simp [ht0.ne', (sub_pos.mpr hα1).ne', sub_ne_zero.mpr hα1.ne]; ring)
  have hae_rem : (fun x ↦ (1 + t) ^ 2 * x ^ 3 / (1 + t * x) ^ 2 -
      (-2 / t - 4 / t ^ 2 + (1 + 2 / t + 1 / t ^ 2) * x + (3 / t ^ 2) * x⁻¹)) =ᵐ[μ]
      fun x ↦ ((-2 * x ^ 3 + 6 * x ^ 2 - 4 * x) * t + (-x ^ 2 + 4 * x - 3)) /
        (t ^ 2 * x * (1 + t * x) ^ 2) := by
    filter_upwards [ae_mem_Icc_edges_marchenkoPasturMeasure hα0 hα1.le] with x ⟨hxa, _⟩
    have hx0 : 0 < x := ha.trans_le hxa
    have hdx : 0 < 1 + t * x := by positivity
    field_simp [ht0.ne', hx0.ne', hdx.ne']; ring
  have hint_mp : Integrable (fun x ↦ (1 + t) ^ 2 * x ^ 3 / (1 + t * x) ^ 2) μ :=
    integrable_mp_of_le_on_Icc hα0.le (by fun_prop) ((1 + t) ^ 2 * b ^ 3) fun x ⟨hx0, hxb⟩ ↦ by
      have hnn : 0 ≤ (1 + t) ^ 2 * x ^ 3 := by positivity
      rw [abs_of_nonneg (div_nonneg hnn (by positivity))]
      exact (div_le_self hnn (by nlinarith [mul_nonneg ht0.le hx0])).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxb 3) (by positivity))
  rw [limitingStabilityMoment2_eq_mp hα0 hα1.le ht0.le, ← hmain,
    ← integral_sub hint_mp hint_poly, integral_congr_ae hae_rem, norm_zpow_neg_three ht0]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hae_bd : ∀ᵐ x ∂μ,
      ‖((-2 * x ^ 3 + 6 * x ^ 2 - 4 * x) * t + (-x ^ 2 + 4 * x - 3)) /
        (t ^ 2 * x * (1 + t * x) ^ 2)‖ ≤ (Knum / a ^ 3) * (t ^ 3)⁻¹ := by
    filter_upwards [ae_mem_Icc_edges_marchenkoPasturMeasure hα0 hα1.le] with x ⟨hxa, hxb⟩
    have hx0 : 0 < x := ha.trans_le hxa
    have hx2 : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0.le hxb 2
    have hx3 : x ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0.le hxb 3
    have hnum1 : |-2 * x ^ 3 + 6 * x ^ 2 - 4 * x| ≤ 2 * b ^ 3 + 6 * b ^ 2 + 4 * b := by
      rw [abs_le]; constructor <;> nlinarith
    have hnum2 : |-x ^ 2 + 4 * x - 3| ≤ b ^ 2 + 4 * b + 3 := by
      rw [abs_le]; constructor <;> nlinarith
    have hnum : |(-2 * x ^ 3 + 6 * x ^ 2 - 4 * x) * t + (-x ^ 2 + 4 * x - 3)| ≤ Knum * t :=
      (abs_add_le _ _).trans <| by
        rw [abs_mul, abs_of_pos ht0]; dsimp [Knum]; nlinarith [hnum1, hnum2, ht1]
    have hden_lo : a ^ 3 * t ^ 4 ≤ t ^ 2 * x * (1 + t * x) ^ 2 :=
      (by ring : a ^ 3 * t ^ 4 = (t ^ 2 * a) * (t * a) ^ 2).trans_le <|
        mul_le_mul (mul_le_mul_of_nonneg_left hxa (sq_nonneg t))
          (pow_le_pow_left₀ (by positivity) (by nlinarith) 2) (by positivity) (by positivity)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ 2 * x * (1 + t * x) ^ 2)]
    exact (div_le_div₀ (by dsimp [Knum]; positivity) hnum (by positivity) hden_lo).trans_eq
      (by field_simp [ha.ne', ht0.ne'])
  simpa using integral_mono_ae (hint_mp.sub hint_poly |>.congr hae_rem |>.norm)
    (integrable_const _) hae_bd

/-- Large-dreaming (`t → ∞`) asymptotic expansion of the Gaussian-approximation `erf` argument:
`μ₁ / √(2 (μ₂ - μ₁^2)) = √(1 - α) t / √(2 α) + O(1)` for `0 < α < 1`. -/
theorem isBigO_dreamingStabilityArg_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun t : ℝ ↦ limitingStabilityMoment1 α t /
        Real.sqrt (2 * (limitingStabilityMoment2 α t - limitingStabilityMoment1 α t ^ 2)) -
      Real.sqrt (1 - α) * t / Real.sqrt (2 * α)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  set c := α / (1 - α)
  have h1_sub : 0 < 1 - α := sub_pos.mpr hα1
  have hc_pos : 0 < c := div_pos hα0 h1_sub
  obtain ⟨C₁, hC₁_ev⟩ := (isBigO_limitingStabilityMoment1_atTop hα0 hα1).bound
  obtain ⟨C₂, hC₂_ev⟩ := (isBigO_limitingStabilityMoment2_atTop hα0 hα1).bound
  set B₁ := max C₁ 1; set B₂ := max C₂ 1
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set M := (B₂ + 2 * B₁ + (c + B₁) ^ 2) / c
  set K := Real.sqrt (1 - α) / Real.sqrt (2 * α)
  have hK_pos : 0 < K := div_pos (Real.sqrt_pos.mpr h1_sub) (Real.sqrt_pos.mpr (by positivity))
  refine IsBigO.of_bound (K * (c + B₁ + M) / Real.sqrt (1 / 2)) ?_
  filter_upwards [hC₁_ev, hC₂_ev, eventually_ge_atTop (max 1 (2 * M))] with t ht1_bd ht2_bd ht_ge
  have ht1 : 1 ≤ t := (le_max_left 1 (2 * M)).trans ht_ge
  have htM : 2 * M ≤ t := (le_max_right 1 (2 * M)).trans ht_ge
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  rw [norm_zpow_neg_three ht0] at ht1_bd ht2_bd
  set r₁ := limitingStabilityMoment1 α t - (1 + c / t ^ 2)
  set r₂ := limitingStabilityMoment2 α t - (1 + 3 * c / t ^ 2)
  have hr₁ : |r₁| ≤ B₁ / t ^ 3 := by
    rw [show r₁ = limitingStabilityMoment1 α t - (1 - α / ((α - 1) * t ^ 2)) by
      dsimp [r₁, c]; field_simp [h1_sub.ne', sub_ne_zero.mpr hα1.ne, ht0.ne']; ring,
      ← Real.norm_eq_abs, div_eq_mul_inv]
    exact ht1_bd.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (by positivity))
  have hr₂ : |r₂| ≤ B₂ / t ^ 3 := by
    rw [show r₂ = limitingStabilityMoment2 α t - (1 - 3 * α / ((α - 1) * t ^ 2)) by
      dsimp [r₂, c]; field_simp [h1_sub.ne', sub_ne_zero.mpr hα1.ne, ht0.ne']; ring,
      ← Real.norm_eq_abs, div_eq_mul_inv]
    exact ht2_bd.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 1) (by positivity))
  have hμ1_sub : |limitingStabilityMoment1 α t - 1| ≤ (c + B₁) / t ^ 2 := by
    have hr₁_t2 : |r₁| ≤ B₁ / t ^ 2 :=
      hr₁.trans (div_le_div_of_nonneg_left hB₁_pos.le (by positivity) (by nlinarith))
    rw [show limitingStabilityMoment1 α t - 1 = c / t ^ 2 + r₁ by dsimp [r₁]; ring]
    exact (abs_add_le _ _).trans <| by
      rw [abs_of_pos (div_pos hc_pos (sq_pos_of_pos ht0))]; linarith [add_div c B₁ (t ^ 2)]
  set δ := (t ^ 2 / c) * (limitingStabilityMoment2 α t - limitingStabilityMoment1 α t ^ 2 -
    c / t ^ 2)
  have hδ_bd : |δ| ≤ M / t := by
    have hsq_t4 : (limitingStabilityMoment1 α t - 1) ^ 2 ≤ ((c + B₁) / t ^ 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hμ1_sub 2
    have hsq_bd : (limitingStabilityMoment1 α t - 1) ^ 2 ≤ (c + B₁) ^ 2 / t ^ 3 :=
      hsq_t4.trans <| (by ring : ((c + B₁) / t ^ 2) ^ 2 = (c + B₁) ^ 2 / t ^ 4).trans_le
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (pow_le_pow_right₀ ht1 (by decide)))
    have h2r : |2 * r₁| ≤ 2 * (B₁ / t ^ 3) := by
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hr₁ (by positivity)
    have htri : |r₂ - 2 * r₁ - (limitingStabilityMoment1 α t - 1) ^ 2| ≤
        (B₂ + 2 * B₁ + (c + B₁) ^ 2) / t ^ 3 := by
      calc |r₂ - 2 * r₁ - (limitingStabilityMoment1 α t - 1) ^ 2|
          ≤ |r₂| + |2 * r₁| + (limitingStabilityMoment1 α t - 1) ^ 2 := by
            linarith [abs_sub (r₂ - 2 * r₁) ((limitingStabilityMoment1 α t - 1) ^ 2),
              abs_sub r₂ (2 * r₁), abs_of_nonneg (sq_nonneg (limitingStabilityMoment1 α t - 1))]
        _ ≤ B₂ / t ^ 3 + 2 * (B₁ / t ^ 3) + (c + B₁) ^ 2 / t ^ 3 := by linarith
        _ = (B₂ + 2 * B₁ + (c + B₁) ^ 2) / t ^ 3 := by ring
    rw [show δ = (t ^ 2 / c) * (r₂ - 2 * r₁ - (limitingStabilityMoment1 α t - 1) ^ 2) by
      dsimp [δ, r₁, r₂]; ring, abs_mul, abs_of_pos (div_pos (sq_pos_of_pos ht0) hc_pos)]
    exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq
      (by dsimp [M]; field_simp [hc_pos.ne', ht0.ne'])
  have hδ_half : |δ| ≤ 1 / 2 := hδ_bd.trans ((div_le_iff₀ ht0).mpr (by linarith))
  have h1δ_ge : 1 / 2 ≤ 1 + δ := by linarith [(abs_le.mp hδ_half).1]
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr h1δ_pos
  have hsqrt_var : Real.sqrt (2 * (limitingStabilityMoment2 α t -
      limitingStabilityMoment1 α t ^ 2)) = (1 / (K * t)) * Real.sqrt (1 + δ) := by
    rw [show 2 * (limitingStabilityMoment2 α t - limitingStabilityMoment1 α t ^ 2) =
      (2 * c / t ^ 2) * (1 + δ) by dsimp [δ]; field_simp [hc_pos.ne', ht0.ne']; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      show Real.sqrt (2 * c) = 1 / K by
        dsimp [c, K]; rw [show 2 * (α / (1 - α)) = (2 * α) / (1 - α) by ring,
          Real.sqrt_div (by positivity), one_div_div],
      Real.sqrt_sq ht0.le]
    field_simp [hK_pos.ne', ht0.ne']
  have hdiff_eq : limitingStabilityMoment1 α t /
        Real.sqrt (2 * (limitingStabilityMoment2 α t - limitingStabilityMoment1 α t ^ 2)) -
        Real.sqrt (1 - α) * t / Real.sqrt (2 * α) =
      K * t * ((limitingStabilityMoment1 α t - 1) + (1 - Real.sqrt (1 + δ))) /
        Real.sqrt (1 + δ) := by
    rw [hsqrt_var, show Real.sqrt (1 - α) * t / Real.sqrt (2 * α) = K * t by dsimp [K]; ring]
    field_simp [hK_pos.ne', ht0.ne', hsqrt_pos.ne']; ring
  have h1_sub_sqrt : |1 - Real.sqrt (1 + δ)| ≤ |δ| := by
    have hden : 0 < 1 + Real.sqrt (1 + δ) := by linarith
    have hprod : |1 - Real.sqrt (1 + δ)| * (1 + Real.sqrt (1 + δ)) = |δ| :=
      (congrArg (|1 - Real.sqrt (1 + δ)| * ·) (abs_of_pos hden).symm).trans <|
        (abs_mul _ _).symm.trans <|
          (congrArg abs (by nlinarith [Real.sq_sqrt h1δ_pos.le] :
            (1 - Real.sqrt (1 + δ)) * (1 + Real.sqrt (1 + δ)) = -δ)).trans (abs_neg δ)
    nlinarith [hprod, mul_nonneg (abs_nonneg (1 - Real.sqrt (1 + δ))) hsqrt_pos.le]
  have hμ1_t1 : |limitingStabilityMoment1 α t - 1| ≤ (c + B₁) / t :=
    hμ1_sub.trans (div_le_div_of_nonneg_left (by positivity) ht0 (by nlinarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, hdiff_eq, abs_div, abs_mul,
    abs_of_pos (mul_pos hK_pos ht0), abs_of_pos hsqrt_pos]
  calc K * t * |(limitingStabilityMoment1 α t - 1) + (1 - Real.sqrt (1 + δ))| / Real.sqrt (1 + δ)
      ≤ K * t * (((c + B₁) / t) + (M / t)) / Real.sqrt (1 / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add hμ1_t1 (h1_sub_sqrt.trans hδ_bd))) (by positivity))
          (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt h1δ_ge)
    _ = K * (c + B₁ + M) / Real.sqrt (1 / 2) := by congr 1; field_simp [ht0.ne']

/-! ### Remark 8: Repaired centered third moment, sign counterexample, and upper bound -/

/-- Centered third moment `𝔼[(Y - p)^3] = -2 p (1 - p^2)` of `Y ∼ Rad(p)` (`p ∈ [-1, 1]`). -/
theorem integral_centered_cube_biasedRademacher {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {Y : Ω → ℝ} {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (hLaw : HasLaw Y (biasedRademacherMeasure p) ν) :
    ∫ ω, (Y ω - p) ^ 3 ∂ν = -2 * p * (1 - p ^ 2) := by
  have hcomp := hLaw.integral_comp (f := fun x : ℝ ↦ (x - p) ^ 3) (by fun_prop)
  dsimp [Function.comp_def] at hcomp
  rw [hcomp, integral_biasedRademacherMeasure hp]; simp only [smul_eq_mul]; ring

private lemma integral_centered_mul_pair_of_ne {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {N : ℕ} {η : Fin N → Ω → ℝ} {p : ℝ}
    (hη : IsIIDBiasedRademacher η p ν) {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) :
    ∫ ω, (η a ω - p) * ((η b ω - p) * (η c ω - p)) ∂ν = 0 := by
  classical
  obtain ⟨hp, hind, hlaw⟩ := isIIDBiasedRademacher_iff.mp hη
  let S : Finset (Fin N) := {a}; let T : Finset (Fin N) := {b, c}
  have hind_pair : (fun ω ↦ η a ω - p) ⟂ᵢ[ν] (fun ω ↦ (η b ω - p) * (η c ω - p)) := by
    simpa [Function.comp_def] using
      (hind.indepFun_finset₀ S T (by simp [S, T, hab, hac]) fun idx ↦ (hlaw idx).aemeasurable).comp
        (by fun_prop : Measurable fun f : S → ℝ ↦ f ⟨a, by simp [S]⟩ - p)
        (by fun_prop : Measurable fun f : T → ℝ ↦
          (f ⟨b, by simp [T]⟩ - p) * (f ⟨c, by simp [T]⟩ - p))
  have ha_mean : ∫ ω, (η a ω - p) ∂ν = 0 := by
    rw [integral_sub (integrable_of_hasLaw_biasedRademacherMeasure (hlaw a)) (integrable_const p),
      integral_of_hasLaw_biasedRademacherMeasure hp (hlaw a), integral_const, probReal_univ,
      one_smul, sub_self]
  rw [hind_pair.integral_fun_mul_eq_mul_integral
    ((hlaw a).aemeasurable.sub_const p).aestronglyMeasurable
    (((hlaw b).aemeasurable.sub_const p).mul
      ((hlaw c).aemeasurable.sub_const p)).aestronglyMeasurable, ha_mean, zero_mul]

/-- Exact centered triple-product expectation for an i.i.d. `Rad(p)` family `η`. -/
theorem integral_centered_triple_prod_iidBiasedRademacher {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {N : ℕ} {η : Fin N → Ω → ℝ} {p : ℝ}
    (hη : IsIIDBiasedRademacher η p ν) (j k l : Fin N) :
    ∫ ω, (η j ω - p) * (η k ω - p) * (η l ω - p) ∂ν =
      if j = k ∧ k = l then -2 * p * (1 - p ^ 2) else 0 := by
  obtain ⟨hp, _, hlaw⟩ := isIIDBiasedRademacher_iff.mp hη
  by_cases hall : j = k ∧ k = l
  · rcases hall with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    simpa [pow_three, mul_assoc] using integral_centered_cube_biasedRademacher hp (hlaw j)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
    by_cases hjk : j = k
    · have hkl : k ≠ l := fun hkl ↦ hall ⟨hjk, hkl⟩
      have hlj : l ≠ j := fun hlj ↦ hkl (hjk.symm.trans hlj.symm)
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        integral_centered_mul_pair_of_ne hη hlj hkl.symm
    · by_cases hjl : j = l
      · have hkl : k ≠ l := fun hkl ↦ hjk (hjl.trans hkl.symm)
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          integral_centered_mul_pair_of_ne hη (Ne.symm hjk) hkl
      · simpa [mul_assoc] using integral_centered_mul_pair_of_ne hη hjk hjl

private lemma integrable_centered_triple_prod_iidBiasedRademacher {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {N : ℕ} {η : Fin N → Ω → ℝ} {p : ℝ}
    (hη : IsIIDBiasedRademacher η p ν) (j k l : Fin N) :
    Integrable (fun ω ↦ (η j ω - p) * (η k ω - p) * (η l ω - p)) ν := by
  obtain ⟨_, _, hlaw⟩ := isIIDBiasedRademacher_iff.mp hη
  have hbd : ∀ m : Fin N, ∀ᵐ ω ∂ν, |η m ω - p| ≤ 1 + |p| := fun m ↦ by
    filter_upwards [ae_abs_eq_one_of_hasLaw_biasedRademacherMeasure (hlaw m)] with ω hω
    exact (abs_sub _ _).trans_eq (by rw [hω])
  refine Integrable.mono' (integrable_const ((1 + |p|) * (1 + |p|) * (1 + |p|)))
    ((((hlaw j).aemeasurable.sub_const p).mul ((hlaw k).aemeasurable.sub_const p)).mul
      ((hlaw l).aemeasurable.sub_const p)).aestronglyMeasurable ?_
  filter_upwards [hbd j, hbd k, hbd l] with _ hj hk hl
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul hj hk (abs_nonneg _) (by positivity)) hl
    (abs_nonneg _) (by positivity)

/-- **Remark 8 (repaired exact third centered moment).** Exact third centered moment of
`noisyAttractiveness` under i.i.d. `Rad(p)` perturbations. -/
theorem integral_centered_cube_noisyAttractiveness {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) {x : Fin N → ℝ}
    (hx : IsBinarySpin x) {η : Fin N → Ω → ℝ} {p : ℝ} (hη : IsIIDBiasedRademacher η p ν)
    (i : Fin N) :
    ∫ ω, (noisyAttractiveness J x (fun j ↦ η j ω) i -
        ∫ ω', noisyAttractiveness J x (fun j ↦ η j ω') i ∂ν) ^ 3 ∂ν =
      -2 * p * (1 - p ^ 2) * ∑ j : Fin N, (J i j) ^ 3 * x i * x j := by
  obtain ⟨hp, _, hlaw⟩ := isIIDBiasedRademacher_iff.mp hη
  have hmean : ∫ ω', noisyAttractiveness J x (fun j ↦ η j ω') i ∂ν =
      ∑ j : Fin N, (J i j * x j * x i) * p := by
    simp_rw [noisyAttractiveness_def, show ∀ (j : Fin N) (ω' : Ω),
      J i j * x j * η j ω' * x i = (J i j * x j * x i) * η j ω' from fun _ _ ↦ by ring]
    rw [integral_sum_finset _ fun j _ ↦
      (integrable_of_hasLaw_biasedRademacherMeasure (hlaw j)).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_of_hasLaw_biasedRademacherMeasure hp (hlaw j)]
  set c : Fin N → ℝ := fun j ↦ J i j * x j * x i
  have hcent : ∀ ω : Ω, (noisyAttractiveness J x (fun j ↦ η j ω) i -
        ∫ ω', noisyAttractiveness J x (fun j ↦ η j ω') i ∂ν) ^ 3 =
      ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (c j * c k * c l) * ((η j ω - p) * (η k ω - p) * (η l ω - p)) := fun ω ↦ by
    rw [hmean, noisyAttractiveness_def, show (∑ j : Fin N, J i j * x j * η j ω * x i) -
        (∑ j : Fin N, (J i j * x j * x i) * p) = ∑ j : Fin N, c j * (η j ω - p) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [c]; ring,
      pow_three, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hcent]
  rw [integral_sum_finset _ fun j _ ↦ integrable_sum_finset _ fun k _ ↦
    integrable_sum_finset _ fun l _ ↦
      (integrable_centered_triple_prod_iidBiasedRademacher hη j k l).const_mul _]
  have hsum_j : ∀ j : Fin N, ∫ ω, (∑ k : Fin N, ∑ l : Fin N,
        (c j * c k * c l) * ((η j ω - p) * (η k ω - p) * (η l ω - p))) ∂ν =
      -2 * p * (1 - p ^ 2) * ((J i j) ^ 3 * x i * x j) := fun j ↦ by
    rw [integral_sum_finset _ fun k _ ↦ integrable_sum_finset _ fun l _ ↦
      (integrable_centered_triple_prod_iidBiasedRademacher hη j k l).const_mul _]
    have hsum_k : ∀ k : Fin N, ∫ ω, (∑ l : Fin N,
          (c j * c k * c l) * ((η j ω - p) * (η k ω - p) * (η l ω - p))) ∂ν =
        if j = k then (c j * c j * c j) * (-2 * p * (1 - p ^ 2)) else 0 := fun k ↦ by
      rw [integral_sum_finset _ fun l _ ↦
        (integrable_centered_triple_prod_iidBiasedRademacher hη j k l).const_mul _]
      simp_rw [integral_const_mul, integral_centered_triple_prod_iidBiasedRademacher hη j k _]
      by_cases hjk : j = k
      · subst hjk
        simp only [true_and, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
      · simp [hjk]
    simp_rw [hsum_k, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [show c j * c j * c j = (J i j) ^ 3 * x i * x j by
      dsimp [c]; linear_combination (J i j) ^ 3 * x i * x j * hx.sq_eq_one i +
        (J i j) ^ 3 * x i ^ 3 * x j * hx.sq_eq_one j]
    ring
  simp_rw [hsum_j, ← Finset.mul_sum]

/-- Concrete basic-storing counterexample (`N = 2, P = 1, t = 0, p = 1 / 2, ξ = (1, 1)`) showing
that the empirical average of the third centered moment is `-3 / 16`, whereas the literal
`+2 p (1 - p^2)` formula printed in Remark 8 gives `+3 / 16`. -/
theorem exists_basicCouplingMatrix_thirdCenteredMoment_ne_posFormula :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsProbabilityMeasure ν)
      (ξ : Matrix (Fin 1) (Fin 2) ℝ) (η : Fin 2 → Ω → ℝ),
      (∀ μ : Fin 1, IsBinarySpin (ξ μ)) ∧ IsIIDBiasedRademacher η (1 / 2) ν ∧
      (1 : ℕ) ≤ 2 ∧ (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
      ((1 / ((2 : ℝ) * (1 : ℝ))) * ∑ μ : Fin 1, ∑ i : Fin 2,
        ∫ ω, (noisyAttractiveness (basicCouplingMatrix ξ 0) (ξ μ) (fun j ↦ η j ω) i -
          ∫ ω', noisyAttractiveness (basicCouplingMatrix ξ 0) (ξ μ) (fun j ↦ η j ω') i ∂ν) ^ 3
          ∂ν = -3 / 16) ∧
      ((2 * (1 / 2) * (1 - (1 / 2 : ℝ) ^ 2) / ((2 : ℝ) * (1 : ℝ))) *
        ∑ i : Fin 2, ∑ μ : Fin 1, ∑ j : Fin 2,
          (basicCouplingMatrix ξ 0 i j) ^ 3 * ξ μ i * ξ μ j = 3 / 16) ∧
      ((1 / ((2 : ℝ) * (1 : ℝ))) * ∑ μ : Fin 1, ∑ i : Fin 2,
        ∫ ω, (noisyAttractiveness (basicCouplingMatrix ξ 0) (ξ μ) (fun j ↦ η j ω) i -
          ∫ ω', noisyAttractiveness (basicCouplingMatrix ξ 0) (ξ μ) (fun j ↦ η j ω') i ∂ν) ^ 3
          ∂ν ≠
        (2 * (1 / 2) * (1 - (1 / 2 : ℝ) ^ 2) / ((2 : ℝ) * (1 : ℝ))) *
          ∑ i : Fin 2, ∑ μ : Fin 1, ∑ j : Fin 2,
            (basicCouplingMatrix ξ 0 i j) ^ 3 * ξ μ i * ξ μ j) := by
  have hp_icc : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  let _ : IsProbabilityMeasure (biasedRademacherMeasure (1 / 2)) :=
    isProbabilityMeasure_biasedRademacherMeasure hp_icc
  let ν : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ biasedRademacherMeasure (1 / 2)
  let ξ : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ 1
  let η : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j ω ↦ ω j
  have hξ : ∀ μ : Fin 1, IsBinarySpin (ξ μ) := fun _ ↦ isBinarySpin_const_one (Fin 2)
  have hη : IsIIDBiasedRademacher η (1 / 2) ν :=
    isIIDBiasedRademacher_iff.mpr
      ⟨hp_icc, iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id), fun j ↦
        ⟨(measurable_pi_apply j).aemeasurable,
          (MeasureTheory.measurePreserving_eval
            (fun _ : Fin 2 ↦ biasedRademacherMeasure (1 / 2)) j).map_eq⟩⟩
  have hJ : ∀ i j : Fin 2, basicCouplingMatrix ξ 0 i j = 1 / 2 := fun i j ↦ by
    rw [basicCouplingMatrix_zero, basicHebbianMatrix_apply, Fin.sum_univ_one]; norm_num [ξ]
  have hlhs : (1 / ((2 : ℝ) * (1 : ℝ))) * ∑ μ : Fin 1, ∑ i : Fin 2,
      ∫ ω, (noisyAttractiveness (basicCouplingMatrix ξ 0) (ξ μ) (fun j ↦ η j ω) i -
        ∫ ω', noisyAttractiveness (basicCouplingMatrix ξ 0) (ξ μ) (fun j ↦ η j ω') i ∂ν) ^ 3
        ∂ν = -3 / 16 := by
    simp_rw [integral_centered_cube_noisyAttractiveness (basicCouplingMatrix ξ 0) (hξ _) hη]
    rw [Fin.sum_univ_one, Fin.sum_univ_two]; simp only [Fin.sum_univ_two, hJ, ξ]; norm_num
  have hrhs : (2 * (1 / 2) * (1 - (1 / 2 : ℝ) ^ 2) / ((2 : ℝ) * (1 : ℝ))) *
      ∑ i : Fin 2, ∑ μ : Fin 1, ∑ j : Fin 2,
        (basicCouplingMatrix ξ 0 i j) ^ 3 * ξ μ i * ξ μ j = 3 / 16 := by
    rw [Fin.sum_univ_two]; simp only [Fin.sum_univ_one, Fin.sum_univ_two, hJ, ξ]; norm_num
  refine ⟨Fin 2 → ℝ, inferInstance, ν, inferInstance, ξ, η, hξ, hη, by decide,
    ⟨by norm_num, by norm_num⟩, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- **Remark 8 (finite-`N` upper bound).** Upper bound `(2 p (1 - p^2) / N) Tr(J(t)^2)` on the
magnitude of the empirical average of the third centered attractiveness moment. -/
theorem abs_avg_thirdCenteredMoment_noisyAttractiveness_le {Ω' : Type*} [MeasurableSpace Ω']
    {ν' : Measure Ω'} [IsProbabilityMeasure ν'] {P N : ℕ} (hN : 0 < N) (hP : 0 < P) (hPN : P ≤ N)
    {t p : ℝ} (ht : 0 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ξ : Matrix (Fin P) (Fin N) ℝ}
    (hξ : ∀ μ, IsBinarySpin (ξ μ)) {η : Fin N → Ω' → ℝ} (hη : IsIIDBiasedRademacher η p ν') :
    |(1 / ((N : ℝ) * (P : ℝ))) * ∑ μ : Fin P, ∑ i : Fin N,
        ∫ ω', (noisyAttractiveness (basicCouplingMatrix ξ t) (ξ μ) (fun j ↦ η j ω') i -
          ∫ ω'', noisyAttractiveness (basicCouplingMatrix ξ t) (ξ μ) (fun j ↦ η j ω'') i ∂ν') ^ 3
          ∂ν'| ≤
      (2 * p * (1 - p ^ 2) / (N : ℝ)) * (basicCouplingMatrix ξ t ^ 2).trace := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hp_coef : 0 ≤ 2 * p * (1 - p ^ 2) := mul_nonneg (by positivity) (by nlinarith [hp0, hp1])
  set J := basicCouplingMatrix ξ t
  simp_rw [integral_centered_cube_noisyAttractiveness J (hξ _) hη]
  rw [show (1 / ((N : ℝ) * (P : ℝ))) * ∑ μ : Fin P, ∑ i : Fin N,
        (-2 * p * (1 - p ^ 2) * ∑ j : Fin N, (J i j) ^ 3 * ξ μ i * ξ μ j) =
      -(2 * p * (1 - p ^ 2) / ((N : ℝ) * (P : ℝ))) *
        ∑ μ : Fin P, ∑ i : Fin N, ∑ j : Fin N, (J i j) ^ 3 * ξ μ i * ξ μ j by
    simp_rw [← Finset.mul_sum]; ring,
    abs_mul, abs_neg, abs_of_nonneg (div_nonneg hp_coef (by positivity))]
  have hsum_bd : |∑ μ : Fin P, ∑ i : Fin N, ∑ j : Fin N, (J i j) ^ 3 * ξ μ i * ξ μ j| ≤
      (P : ℝ) * (J ^ 2).trace := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hμ_bd : ∀ μ : Fin P,
        |∑ i : Fin N, ∑ j : Fin N, (J i j) ^ 3 * ξ μ i * ξ μ j| ≤ (J ^ 2).trace := fun μ ↦ by
      rw [trace_sq_of_isSymm (isSymm_basicCouplingMatrix ξ t)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_mul, (hξ μ).abs_eq_one i, (hξ μ).abs_eq_one j, mul_one, mul_one, abs_pow,
        pow_succ |J i j| 2, sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (abs_basicCouplingMatrix_entry_le_one hN hPN hξ ht i j)
    calc ∑ μ : Fin P, |∑ i : Fin N, ∑ j : Fin N, (J i j) ^ 3 * ξ μ i * ξ μ j|
        ≤ ∑ _ : Fin P, (J ^ 2).trace := Finset.sum_le_sum fun μ _ ↦ hμ_bd μ
      _ = (P : ℝ) * (J ^ 2).trace := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hsum_bd (div_nonneg hp_coef (by positivity))).trans_eq
    (by field_simp [hN0.ne', hP0.ne'])

/-- **Remark 8 (thermodynamic limit of the upper bound).** Almost-sure convergence of
`(2 p (1 - p^2) / N) Tr(J(t)^2)` to `2 p (1 - p^2) ∫ λ^2 dμ^t(λ)` as `N → ∞`. -/
theorem ae_tendsto_thirdCenteredMomentBound {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) (p : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ+ ↦ (2 * p * (1 - p ^ 2) / ((N : ℕ) : ℝ)) *
        (basicCouplingMatrix (patternSlice (ξ · ω) (P N) N) t ^ 2).trace)
      atTop (𝓝 (2 * p * (1 - p ^ 2) * ∫ lam, lam ^ 2 ∂basicLimitingMeasure α t)) := by
  filter_upwards [ae_tendsto_normalized_trace_sq_basicCouplingMatrix hTDL hξ ht] with ω hω
  exact (hω.const_mul (2 * p * (1 - p ^ 2))).congr fun _ ↦ by ring

end Papers.arxiv_2401_16114
