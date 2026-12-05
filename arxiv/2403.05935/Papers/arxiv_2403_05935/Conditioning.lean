module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruhui Jin, Qin Li, Anjali Nair, Samuel
   Stechmann, "Unique reconstruction for discretized inverse problems: a random sketching
   approach via subsampling", arXiv:2403.05935 (v1), https://arxiv.org/abs/2403.05935, DOI:
   https://doi.org/10.1088/1361-6420/adc14e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HoeffdingSubsampling
public import Papers.arxiv_2403_05935.ProblemSetup

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Spectral Parameters, Sample-Size Admissibility, and Lemma 3

Formalizes Section 2.2 and Section 3.1 of Jin, Li, Nair, and Stechmann (`arXiv:2403.05935v1`):
- Definition 1: diagonal variation parameters `diagLowerParam`
  (`\ell`) and `diagUpperParam` (`L`) in Equation `(12)`, and
  off-diagonal coherence parameter `coherenceParam` (`\mu`) in Equation `(13)`, together with
  positive-scaling invariance.
- Distortion term `distortion` (`\tau(m)`) in Equation `(16)`, sample
  size admissibility `isAdmissibleSampleSize` in Equation `(14)`, the
  condition-number threshold bound in Equation `(17)`, and
  the Cauchy–Schwarz rank bounds from Section 2.2.
- Lemma 3 (`\label{prob comparison}`, Section 3.1 `\label{proof: prob comparison}`): deterministic
  Weyl perturbation `subsampledHessian_isUnit_and_cond_le_of_offDiag_le` and event probability
  comparison `prob_conditionNumber_le_ge_prob_offDiag_le` (plus the with-replacement counterpart
  `prob_conditionNumber_le_ge_prob_offDiag_le_withReplacement`).
-/

public section

open scoped InnerProductSpace Matrix ComplexOrder Matrix.Norms.L2Operator ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2403_05935

section SpectralParameters

/-- Frobenius norm `\|\mathbf{H}\|_F = \left(\sum_{i, j} \mathbf{H}_{i, j}^2\right)^{1/2}`
of a real square matrix. -/
noncomputable def frobeniusNorm {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, ∑ j : Fin N, H i j ^ 2)

theorem frobeniusNorm_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    frobeniusNorm H = Real.sqrt (∑ i : Fin N, ∑ j : Fin N, H i j ^ 2) := by
  unfold frobeniusNorm
  rfl

theorem frobeniusNorm_nonneg {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ frobeniusNorm H :=
  Real.sqrt_nonneg _

theorem frobeniusNorm_sq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    frobeniusNorm H ^ 2 = ∑ i : Fin N, ∑ j : Fin N, H i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem frobeniusNorm_pos_of_diag_pos {N : ℕ} [NeZero N] {H : Matrix (Fin N) (Fin N) ℝ}
    (hdiag : ∀ i : Fin N, 0 < H i i) : 0 < frobeniusNorm H := by
  unfold frobeniusNorm
  refine Real.sqrt_pos.mpr ?_
  have h0 : 0 < H 0 0 ^ 2 := sq_pos_of_pos (hdiag 0)
  have hrow : H 0 0 ^ 2 ≤ ∑ j : Fin N, H 0 j ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  have htot : ∑ j : Fin N, H 0 j ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, H i j ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  linarith

theorem frobeniusNorm_smul_pos {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) {c : ℝ} (hc : 0 < c) :
    frobeniusNorm (c • H) = c * frobeniusNorm H := by
  unfold frobeniusNorm
  have hsum : ∑ i : Fin N, ∑ j : Fin N, (c • H) i j ^ 2 =
      c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, H i j ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

/-- **Definition 1 (`\label{def: parameters}`, Equation `(12)`)**: lower diagonal variation
parameter `\ell(\mathbf{H}^N) = \frac{N}{\mathrm{Tr}(\mathbf{H}^N)} \min_i \mathbf{H}^N_{i, i}`. -/
noncomputable def diagLowerParam {N : ℕ} [NeZero N] (H : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (N : ℝ) / H.trace * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ H i i)

theorem diagLowerParam_def {N : ℕ} [NeZero N] (H : Matrix (Fin N) (Fin N) ℝ) :
    diagLowerParam H =
      (N : ℝ) / H.trace * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ H i i) := by
  unfold diagLowerParam
  rfl

/-- **Definition 1 (`\label{def: parameters}`, Equation `(12)`)**: upper diagonal variation
parameter `L(\mathbf{H}^N) = \frac{N}{\mathrm{Tr}(\mathbf{H}^N)} \max_i \mathbf{H}^N_{i, i}`. -/
noncomputable def diagUpperParam {N : ℕ} [NeZero N] (H : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (N : ℝ) / H.trace * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ H i i)

/-- **Definition 1 (`\label{def: parameters}`, Equation `(13)`)**: off-diagonal coherence
parameter `\mu(\mathbf{H}^N) = \frac{N}{\|\mathbf{H}^N\|_F} \max_{i_1 \neq i_2}
|\mathbf{H}^N_{i_1, i_2}|`. -/
noncomputable def coherenceParam {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (N : ℝ) / frobeniusNorm H *
    sSup {r : ℝ | ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ |H i₁ i₂| = r}

theorem coherenceParam_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    coherenceParam H =
      (N : ℝ) / frobeniusNorm H *
        sSup {r : ℝ | ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ |H i₁ i₂| = r} := by
  unfold coherenceParam
  rfl

theorem diagLowerParam_pos {N : ℕ} [NeZero N] {H : Matrix (Fin N) (Fin N) ℝ}
    (hdiag : ∀ i : Fin N, 0 < H i i) : 0 < diagLowerParam H := by
  unfold diagLowerParam
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have htr : 0 < H.trace := Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty
  have hinf : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ H i i) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hdiag i
  positivity

theorem diagLowerParam_le_diag {N : ℕ} [NeZero N] {H : Matrix (Fin N) (Fin N) ℝ}
    (htr : 0 < H.trace) (i : Fin N) :
    diagLowerParam H * (H.trace / (N : ℝ)) ≤ H i i := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold diagLowerParam
  have hcancel : (N : ℝ) / H.trace *
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin N ↦ H k k) * (H.trace / (N : ℝ)) =
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin N ↦ H k k) := by
    field_simp [hN, htr.ne']
  rw [hcancel]
  exact Finset.inf'_le (fun k : Fin N ↦ H k k) (Finset.mem_univ i)

theorem diag_le_diagUpperParam {N : ℕ} [NeZero N] {H : Matrix (Fin N) (Fin N) ℝ}
    (htr : 0 < H.trace) (i : Fin N) :
    H i i ≤ diagUpperParam H * (H.trace / (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold diagUpperParam
  have hcancel : (N : ℝ) / H.trace *
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ H k k) * (H.trace / (N : ℝ)) =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ H k k) := by
    field_simp [hN, htr.ne']
  rw [hcancel]
  exact Finset.le_sup' (fun k : Fin N ↦ H k k) (Finset.mem_univ i)

theorem diagLowerParam_le_one {N : ℕ} [NeZero N] {H : Matrix (Fin N) (Fin N) ℝ}
    (htr : 0 < H.trace) : diagLowerParam H ≤ 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsum : ∑ _i : Fin N, (diagLowerParam H * (H.trace / (N : ℝ))) ≤ ∑ i : Fin N, H i i :=
    Finset.sum_le_sum fun i _ ↦ diagLowerParam_le_diag htr i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmul : (N : ℝ) * (diagLowerParam H * (H.trace / (N : ℝ))) = diagLowerParam H * H.trace := by
    field_simp [hN.ne']
  rw [hmul] at hsum
  change diagLowerParam H * H.trace ≤ H.trace at hsum
  nlinarith

theorem one_le_diagUpperParam {N : ℕ} [NeZero N] {H : Matrix (Fin N) (Fin N) ℝ}
    (htr : 0 < H.trace) : 1 ≤ diagUpperParam H := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsum : ∑ i : Fin N, H i i ≤ ∑ _i : Fin N, (diagUpperParam H * (H.trace / (N : ℝ))) :=
    Finset.sum_le_sum fun i _ ↦ diag_le_diagUpperParam htr i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmul : (N : ℝ) * (diagUpperParam H * (H.trace / (N : ℝ))) = diagUpperParam H * H.trace := by
    field_simp [hN.ne']
  rw [hmul] at hsum
  change H.trace ≤ diagUpperParam H * H.trace at hsum
  nlinarith

private lemma offDiag_set_bddAbove {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    BddAbove {r : ℝ | ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ |H i₁ i₂| = r} := by
  refine ⟨frobeniusNorm H, ?_⟩
  rintro _ ⟨i₁, i₂, _, rfl⟩
  have hsq : |H i₁ i₂| ^ 2 ≤ frobeniusNorm H ^ 2 := by
    rw [sq_abs, frobeniusNorm_sq]
    have hrow : H i₁ i₂ ^ 2 ≤ ∑ j : Fin N, H i₁ j ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₂)
    have htot : ∑ j : Fin N, H i₁ j ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, H i j ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₁)
    exact hrow.trans htot
  exact le_of_sq_le_sq hsq (frobeniusNorm_nonneg H)

theorem coherenceParam_nonneg {N : ℕ} (hN2 : 2 ≤ N) (H : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ coherenceParam H := by
  unfold coherenceParam
  have hne : {r : ℝ | ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ |H i₁ i₂| = r}.Nonempty := by
    refine ⟨|H ⟨0, by omega⟩ ⟨1, by omega⟩|, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_, rfl⟩
    intro h
    have := congrArg Fin.val h
    simp at this
  have hsup : 0 ≤ sSup {r : ℝ | ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ |H i₁ i₂| = r} :=
    le_csSup_of_le (offDiag_set_bddAbove H) hne.some_mem (by
      rcases hne.some_mem with ⟨i₁, i₂, _, h_eq⟩
      rw [← h_eq]
      exact abs_nonneg _)
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg N) (frobeniusNorm_nonneg H)) hsup

theorem abs_offDiag_le_coherenceParam {N : ℕ} [NeZero N] {H : Matrix (Fin N) (Fin N) ℝ}
    (hF : 0 < frobeniusNorm H) {i₁ i₂ : Fin N} (hij : i₁ ≠ i₂) :
    |H i₁ i₂| ≤ coherenceParam H * (frobeniusNorm H / (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold coherenceParam
  have hcancel : (N : ℝ) / frobeniusNorm H *
      sSup {r : ℝ | ∃ a b : Fin N, a ≠ b ∧ |H a b| = r} * (frobeniusNorm H / (N : ℝ)) =
      sSup {r : ℝ | ∃ a b : Fin N, a ≠ b ∧ |H a b| = r} := by
    field_simp [hN, hF.ne']
  rw [hcancel]
  exact le_csSup (offDiag_set_bddAbove H) ⟨i₁, i₂, hij, rfl⟩

/-- Positive scalar invariance of `\ell, L, \mu` (Section 2.2). -/
theorem diagLowerParam_smul_pos {N : ℕ} [NeZero N] (H : Matrix (Fin N) (Fin N) ℝ)
    {c : ℝ} (hc : 0 < c) :
    diagLowerParam (c • H) = diagLowerParam H := by
  unfold diagLowerParam
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ (c • H) i i) =
      c * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ H i i) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : Fin N ↦ H k k)
      calc Finset.univ.inf' Finset.univ_nonempty (fun k : Fin N ↦ (c • H) k k)
          ≤ (c • H) i₀ i₀ := Finset.inf'_le _ (Finset.mem_univ i₀)
        _ = c * Finset.univ.inf' Finset.univ_nonempty (fun k : Fin N ↦ H k k) := by
            simp only [Matrix.smul_apply, smul_eq_mul, hi₀]
    · rw [Finset.le_inf'_iff]
      intro i _
      exact mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun k : Fin N ↦ H k k) (Finset.mem_univ i)) hc.le
  rw [hinf, Matrix.trace_smul, smul_eq_mul]
  field_simp [hc.ne']

theorem diagUpperParam_smul_pos {N : ℕ} [NeZero N] (H : Matrix (Fin N) (Fin N) ℝ)
    {c : ℝ} (hc : 0 < c) :
    diagUpperParam (c • H) = diagUpperParam H := by
  unfold diagUpperParam
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ (c • H) i i) =
      c * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ H i i) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty (fun i : Fin N ↦ (c • H) i i) fun i _ ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ H k k) (Finset.mem_univ i)) hc.le
    · rw [← le_div_iff₀' hc]
      refine Finset.sup'_le Finset.univ_nonempty (fun i : Fin N ↦ H i i) fun i _ ↦ ?_
      rw [le_div_iff₀' hc]
      have hle : (c • H) i i ≤
          Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ (c • H) k k) :=
        Finset.le_sup' (fun k : Fin N ↦ (c • H) k k) (Finset.mem_univ i)
      simpa only [Matrix.smul_apply, smul_eq_mul] using hle
  rw [hsup, Matrix.trace_smul, smul_eq_mul]
  field_simp [hc.ne']

theorem coherenceParam_smul_pos {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) {c : ℝ} (hc : 0 < c) :
    coherenceParam (c • H) = coherenceParam H := by
  unfold coherenceParam
  rw [frobeniusNorm_smul_pos H hc]
  have hset : {r : ℝ | ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ |(c • H) i₁ i₂| = r} =
      (fun r ↦ c * r) '' {r : ℝ | ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ |H i₁ i₂| = r} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, Matrix.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg hc.le]
    constructor
    · rintro ⟨i₁, i₂, hij, rfl⟩
      exact ⟨|H i₁ i₂|, ⟨i₁, i₂, hij, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i₁, i₂, hij, rfl⟩, rfl⟩
      exact ⟨i₁, i₂, hij, rfl⟩
  by_cases hne : {r : ℝ | ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ |H i₁ i₂| = r}.Nonempty
  · have hsup : sSup {r : ℝ | ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ |(c • H) i₁ i₂| = r} =
        c * sSup {r : ℝ | ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ |H i₁ i₂| = r} := by
      rw [hset]
      refine le_antisymm ?_ ?_
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨r, hr, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup (offDiag_set_bddAbove H) hr) hc.le
      · rw [← le_div_iff₀' hc]
        refine csSup_le hne fun r hr ↦ ?_
        rw [le_div_iff₀' hc, ← hset]
        rcases hr with ⟨i₁, i₂, hij, rfl⟩
        exact le_csSup (offDiag_set_bddAbove (c • H))
          ⟨i₁, i₂, hij, by simp [Matrix.smul_apply, abs_mul, abs_of_nonneg hc.le]⟩
    rw [hsup]
    field_simp [hc.ne']
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hset_empty : {r : ℝ | ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ |(c • H) i₁ i₂| = r} = ∅ := by
      rw [hset, hne, Set.image_empty]
    rw [hne, hset_empty, Real.sSup_empty, mul_zero, mul_zero]

end SpectralParameters

section DistortionAndAdmissibility

/-- **Equation `(16)`**: spectral distortion parameter `\tau(m)`
governing the subsampling perturbation of `\mathbf{H}^N_s`. -/
noncomputable def distortion {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (r m : ℕ) : ℝ :=
  Real.exp (1 / 4 : ℝ) *
    (2 * (m : ℝ) * (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace) +
      12 * coherenceParam H * Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) *
        (frobeniusNorm H / H.trace))

theorem distortion_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (r m : ℕ) :
    distortion H r m =
      Real.exp (1 / 4 : ℝ) *
        (2 * (m : ℝ) * (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace) +
          12 * coherenceParam H * Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) *
            (frobeniusNorm H / H.trace)) := by
  unfold distortion
  rfl

/-- Admissibility condition on the subsampling dimension `m` in Theorem 2 (`\label{thm:
well-conditioned hess}`, Equation `(14)` `\label{eqn: m est}`). -/
def isAdmissibleSampleSize {N : ℕ} [NeZero N] (H : Matrix (Fin N) (Fin N) ℝ) (r m : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ r ∧ r ≤ N ∧ 2 ≤ r ∧ Even N ∧ (∀ i : Fin N, 0 < H i i) ∧
    (m : ℝ) ≤ diagLowerParam H / (146 * Real.exp (1 / 4 : ℝ)) *
      (H.trace / ‖H.toEuclideanLin.toContinuousLinearMap‖ - 1) ∧
    (m : ℝ) ≤ diagLowerParam H ^ 2 /
      (149 * Real.exp (1 / 2 : ℝ) * coherenceParam H ^ 2 * Real.log (r : ℝ)) *
      (H.trace ^ 2 / frobeniusNorm H ^ 2)

theorem isAdmissibleSampleSize_iff {N : ℕ} [NeZero N] (H : Matrix (Fin N) (Fin N) ℝ) (r m : ℕ) :
    isAdmissibleSampleSize H r m ↔
      1 ≤ m ∧ m ≤ r ∧ r ≤ N ∧ 2 ≤ r ∧ Even N ∧ (∀ i : Fin N, 0 < H i i) ∧
        (m : ℝ) ≤ diagLowerParam H / (146 * Real.exp (1 / 4 : ℝ)) *
          (H.trace / ‖H.toEuclideanLin.toContinuousLinearMap‖ - 1) ∧
        (m : ℝ) ≤ diagLowerParam H ^ 2 /
          (149 * Real.exp (1 / 2 : ℝ) * coherenceParam H ^ 2 * Real.log (r : ℝ)) *
          (H.trace ^ 2 / frobeniusNorm H ^ 2) :=
  Iff.rfl

theorem opNorm_pos_of_diag_pos {N : ℕ} [NeZero N] {H : Matrix (Fin N) (Fin N) ℝ}
    (hdiag : ∀ i : Fin N, 0 < H i i) :
    0 < ‖H.toEuclideanLin.toContinuousLinearMap‖ := by
  let e₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hle := ContinuousLinearMap.le_opNorm H.toEuclideanLin.toContinuousLinearMap e₀
  rw [he₀, mul_one] at hle
  have hcomp : H 0 0 ≤ ‖H.toEuclideanLin e₀‖ := by
    have h1 := PiLp.norm_apply_le (H.toEuclideanLin e₀) 0
    have h2 : (H.toEuclideanLin e₀) 0 = H 0 0 := by
      simp [e₀, Matrix.toLpLin_apply]
    rw [h2, Real.norm_of_nonneg (hdiag 0).le] at h1
    exact h1
  exact lt_of_lt_of_le (hdiag 0) (hcomp.trans hle)

theorem distortion_nonneg {N : ℕ} [NeZero N] {H : Matrix (Fin N) (Fin N) ℝ} {r m : ℕ}
    (hadm : isAdmissibleSampleSize H r m) :
    0 ≤ distortion H r m := by
  rcases hadm with ⟨_, _, hrN, hr2, _, hdiag, _, _⟩
  have hN2 : 2 ≤ N := hr2.trans hrN
  have htr_nn : 0 ≤ H.trace := (Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty).le
  have hF_nn : 0 ≤ frobeniusNorm H := frobeniusNorm_nonneg H
  have hmu : 0 ≤ coherenceParam H := coherenceParam_nonneg hN2 H
  have hlog : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
  unfold distortion
  positivity

/-- **Equation `(17)`**: under `\eqref{eqn: m est}`,
`\ell - \tau(m) \ge \frac{\ell \|\mathbf{H}^N\|_2}{73 \mathrm{Tr}(\mathbf{H}^N)} > 0`
and `\frac{L + \tau(m)}{\ell - \tau(m)} \le \frac{73 r (L + \ell)}{\ell}`. -/
theorem distortion_lt_diagLowerParam_and_ratio_le {N : ℕ} [NeZero N]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef) {r m : ℕ}
    (hrank : H.rank ≤ r) (hadm : isAdmissibleSampleSize H r m) :
    diagLowerParam H * (‖H.toEuclideanLin.toContinuousLinearMap‖ / (73 * H.trace)) ≤
      diagLowerParam H - distortion H r m ∧
    0 < diagLowerParam H - distortion H r m ∧
    (diagUpperParam H + distortion H r m) / (diagLowerParam H - distortion H r m) ≤
      73 * (r : ℝ) * (diagUpperParam H + diagLowerParam H) / diagLowerParam H := by
  rcases hadm with ⟨hm1, _, hrN, hr2, _, hdiag, hm_op, hm_frob⟩
  have hN2 : 2 ≤ N := hr2.trans hrN
  have htr : 0 < H.trace := Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty
  have hop : 0 < ‖H.toEuclideanLin.toContinuousLinearMap‖ := opNorm_pos_of_diag_pos hdiag
  have hF : 0 < frobeniusNorm H := frobeniusNorm_pos_of_diag_pos hdiag
  have hℓ : 0 < diagLowerParam H := diagLowerParam_pos hdiag
  have hL : 0 < diagUpperParam H :=
    lt_of_lt_of_le zero_lt_one (one_le_diagUpperParam htr)
  have hmu : 0 ≤ coherenceParam H := coherenceParam_nonneg hN2 H
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hlog : 0 < Real.log (r : ℝ) := Real.log_pos hr_gt1
  have hexp4 : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
  have hterm1 : Real.exp (1 / 4 : ℝ) * (2 * (m : ℝ) *
      (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace)) ≤
      diagLowerParam H / 73 -
        diagLowerParam H * (‖H.toEuclideanLin.toContinuousLinearMap‖ / (73 * H.trace)) := by
    have h1 := mul_le_mul_of_nonneg_left hm_op
      (by positivity : 0 ≤ Real.exp (1 / 4 : ℝ) * 2 *
        (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace))
    calc Real.exp (1 / 4 : ℝ) * (2 * (m : ℝ) *
          (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace))
        = (Real.exp (1 / 4 : ℝ) * 2 *
            (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace)) * (m : ℝ) := by ring
      _ ≤ (Real.exp (1 / 4 : ℝ) * 2 *
            (‖H.toEuclideanLin.toContinuousLinearMap‖ / H.trace)) *
            (diagLowerParam H / (146 * Real.exp (1 / 4 : ℝ)) *
              (H.trace / ‖H.toEuclideanLin.toContinuousLinearMap‖ - 1)) := h1
      _ = diagLowerParam H / 73 -
            diagLowerParam H * (‖H.toEuclideanLin.toContinuousLinearMap‖ / (73 * H.trace)) := by
            field_simp [hexp4.ne', htr.ne', hop.ne']
            ring
  have hterm2 : Real.exp (1 / 4 : ℝ) * (12 * coherenceParam H *
      Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) * (frobeniusNorm H / H.trace)) ≤
      (72 / 73 : ℝ) * diagLowerParam H := by
    by_cases hmu0 : coherenceParam H = 0
    · simp only [hmu0, mul_zero, zero_mul]
      positivity
    · have hmu_pos : 0 < coherenceParam H := lt_of_le_of_ne hmu (Ne.symm hmu0)
      have hexp2 : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hsq_le : (Real.exp (1 / 4 : ℝ) * (12 * coherenceParam H *
          Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) * (frobeniusNorm H / H.trace))) ^ 2 ≤
          ((72 / 73 : ℝ) * diagLowerParam H) ^ 2 := by
        have hsqrt_sq : Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) ^ 2 = (m : ℝ) * Real.log (r : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hmul_sq : (Real.exp (1 / 4 : ℝ) * (12 * coherenceParam H *
            Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) * (frobeniusNorm H / H.trace))) ^ 2 =
            (Real.exp (1 / 2 : ℝ) * 144 * coherenceParam H ^ 2 * Real.log (r : ℝ) *
              (frobeniusNorm H ^ 2 / H.trace ^ 2)) * (m : ℝ) := by
          rw [hexp2]
          calc (Real.exp (1 / 4 : ℝ) * (12 * coherenceParam H *
                Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) * (frobeniusNorm H / H.trace))) ^ 2
              = Real.exp (1 / 4 : ℝ) ^ 2 * 144 * coherenceParam H ^ 2 *
                  Real.sqrt ((m : ℝ) * Real.log (r : ℝ)) ^ 2 *
                  (frobeniusNorm H ^ 2 / H.trace ^ 2) := by ring
            _ = (Real.exp (1 / 4 : ℝ) ^ 2 * 144 * coherenceParam H ^ 2 * Real.log (r : ℝ) *
                  (frobeniusNorm H ^ 2 / H.trace ^ 2)) * (m : ℝ) := by
                  rw [hsqrt_sq]; ring
        rw [hmul_sq]
        have hcoeff_nn : 0 ≤ Real.exp (1 / 2 : ℝ) * 144 * coherenceParam H ^ 2 * Real.log (r : ℝ) *
            (frobeniusNorm H ^ 2 / H.trace ^ 2) := by positivity
        calc (Real.exp (1 / 2 : ℝ) * 144 * coherenceParam H ^ 2 * Real.log (r : ℝ) *
              (frobeniusNorm H ^ 2 / H.trace ^ 2)) * (m : ℝ)
            ≤ (Real.exp (1 / 2 : ℝ) * 144 * coherenceParam H ^ 2 * Real.log (r : ℝ) *
                (frobeniusNorm H ^ 2 / H.trace ^ 2)) *
                (diagLowerParam H ^ 2 /
                  (149 * Real.exp (1 / 2 : ℝ) * coherenceParam H ^ 2 * Real.log (r : ℝ)) *
                  (H.trace ^ 2 / frobeniusNorm H ^ 2)) :=
              mul_le_mul_of_nonneg_left hm_frob hcoeff_nn
          _ = (144 / 149 : ℝ) * diagLowerParam H ^ 2 := by
              have hexp12 : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
              field_simp [hexp12.ne', hmu_pos.ne', hlog.ne', hF.ne', htr.ne']
          _ ≤ ((72 / 73 : ℝ) * diagLowerParam H) ^ 2 := by
              nlinarith [sq_pos_of_pos hℓ]
      exact le_of_sq_le_sq hsq_le (by positivity)
  have htau_le : distortion H r m ≤
      diagLowerParam H -
        diagLowerParam H * (‖H.toEuclideanLin.toContinuousLinearMap‖ / (73 * H.trace)) := by
    unfold distortion
    rw [mul_add]
    linarith
  have hdiff_ge :
      diagLowerParam H * (‖H.toEuclideanLin.toContinuousLinearMap‖ / (73 * H.trace)) ≤
        diagLowerParam H - distortion H r m := by linarith
  have hdiff_pos : 0 < diagLowerParam H - distortion H r m :=
    lt_of_lt_of_le (by positivity) hdiff_ge
  have htr_le_r : H.trace ≤ (r : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖ :=
    Matrix.trace_le_rank_mul_opNorm_of_posSemidef hH hrank
  have hratio : (diagUpperParam H + distortion H r m) / (diagLowerParam H - distortion H r m) ≤
      73 * (r : ℝ) * (diagUpperParam H + diagLowerParam H) / diagLowerParam H := by
    calc (diagUpperParam H + distortion H r m) / (diagLowerParam H - distortion H r m)
        ≤ (diagUpperParam H + diagLowerParam H) /
            (diagLowerParam H * (‖H.toEuclideanLin.toContinuousLinearMap‖ / (73 * H.trace))) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hdiff_ge
      _ = (73 * (diagUpperParam H + diagLowerParam H) / diagLowerParam H) *
            (H.trace / ‖H.toEuclideanLin.toContinuousLinearMap‖) := by
          field_simp [hℓ.ne', hop.ne', htr.ne']
      _ ≤ (73 * (diagUpperParam H + diagLowerParam H) / diagLowerParam H) * (r : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hop]
          exact htr_le_r
      _ = 73 * (r : ℝ) * (diagUpperParam H + diagLowerParam H) / diagLowerParam H := by ring
  exact ⟨hdiff_ge, hdiff_pos, hratio⟩

/-- Section 2.2 rank bound: `\mathrm{Tr}(\mathbf{H}^N) / \|\mathbf{H}^N\|_2 \le r` for positive
semidefinite `\mathbf{H}^N` of rank at most `r`. -/
theorem trace_div_opNorm_le_rank {N r : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.PosSemidef) (hop : 0 < ‖H.toEuclideanLin.toContinuousLinearMap‖)
    (hrank : H.rank ≤ r) :
    H.trace / ‖H.toEuclideanLin.toContinuousLinearMap‖ ≤ (r : ℝ) := by
  rw [div_le_iff₀ hop]
  exact Matrix.trace_le_rank_mul_opNorm_of_posSemidef hH hrank

/-- Section 2.2 Cauchy–Schwarz rank bound: `\mathrm{Tr}(\mathbf{H}^N)^2 / \|\mathbf{H}^N\|_F^2
\le r` for positive semidefinite `\mathbf{H}^N` of rank at most `r`. -/
theorem trace_sq_div_frobeniusNorm_sq_le_rank {N r : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.PosSemidef) (hF : 0 < frobeniusNorm H) (hrank : H.rank ≤ r) :
    H.trace ^ 2 / frobeniusNorm H ^ 2 ≤ (r : ℝ) := by
  classical
  obtain ⟨U, d, hU_t, _, hdiag_eq⟩ := Matrix.exists_orth_diag_of_isHermitian hH.1
  have hd_nn : ∀ i : Fin N, 0 ≤ d i := by
    intro i
    have hdiag_psd : (Matrix.diagonal d).PosSemidef := by
      have heq : Matrix.diagonal d = Uᵀ * H * U := by
        rw [hdiag_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_t, Matrix.one_mul,
          Matrix.mul_assoc, hU_t, Matrix.mul_one]
      rw [heq]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.mul_mul_conjTranspose_same Uᵀ
    simpa [Matrix.diag_apply] using hdiag_psd.diag_nonneg
  have htr_eq : H.trace = ∑ i : Fin N, d i := by
    rw [hdiag_eq, Matrix.trace_mul_cycle, hU_t, Matrix.one_mul, Matrix.trace_diagonal]
  have hF_eq : frobeniusNorm H ^ 2 = ∑ i : Fin N, d i ^ 2 := by
    have htr_sq : frobeniusNorm H ^ 2 = (Hᵀ * H).trace := by
      rw [frobeniusNorm_sq, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [Finset.sum_comm]
    have hprod : Hᵀ * H = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
      rw [hdiag_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      calc U * (Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
          = U * (Matrix.diagonal d * ((Uᵀ * U) * (Matrix.diagonal d * Uᵀ))) := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
              rw [hU_t, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
    rw [htr_sq, hprod, Matrix.trace_mul_cycle, hU_t, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    simp [Matrix.trace_diagonal, sq]
  let supp : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ d i ≠ 0
  have hsupp_card : supp.card ≤ r := by
    have hrank_diag : (Matrix.diagonal d).rank = supp.card := by
      rw [Matrix.rank_diagonal, Fintype.card_subtype]
    have hrank_eq : (Matrix.diagonal d).rank = H.rank := by
      have heq : Matrix.diagonal d = Uᵀ * H * U := by
        rw [hdiag_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_t, Matrix.one_mul,
          Matrix.mul_assoc, hU_t, Matrix.mul_one]
      refine le_antisymm ?_ ?_
      · rw [heq]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      · calc H.rank = (U * Matrix.diagonal d * Uᵀ).rank := by rw [← hdiag_eq]
          _ ≤ (Matrix.diagonal d).rank :=
              (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    omega
  have hsum_supp : ∑ i : Fin N, d i = ∑ i ∈ supp, d i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt supp (fun _ ↦ (1 : ℝ)) d
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcs_sq : (∑ i ∈ supp, d i) ^ 2 ≤ (supp.card : ℝ) * ∑ i ∈ supp, d i ^ 2 := by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hd_nn i) hcs 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    exact h1
  have hsub_sq : ∑ i ∈ supp, d i ^ 2 ≤ ∑ i : Fin N, d i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [div_le_iff₀ (sq_pos_of_pos hF), htr_eq, hF_eq, hsum_supp]
  calc (∑ i ∈ supp, d i) ^ 2
      ≤ (supp.card : ℝ) * ∑ i ∈ supp, d i ^ 2 := hcs_sq
    _ ≤ (r : ℝ) * ∑ i : Fin N, d i ^ 2 :=
        mul_le_mul (by exact_mod_cast hsupp_card) hsub_sq
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg r)

end DistortionAndAdmissibility

section ProbabilityComparison

private lemma l2_opNorm_eq_toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  rfl

private lemma exists_diag_eq_eigenvalue_diagonal {m : ℕ} (d : Fin m → ℝ)
    (i : Fin m) :
    ∃ k : Fin m, (Matrix.isHermitian_diagonal d).eigenvalues i = d k := by
  let hD := Matrix.isHermitian_diagonal d
  have hv := hD.mulVec_eigenvectorBasis i
  have hne : (hD.eigenvectorBasis i).ofLp ≠ 0 := by
    intro h0
    have hn := hD.eigenvectorBasis.norm_eq_one i
    rw [show hD.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  refine ⟨k, ?_⟩
  have hrow := congrFun hv k
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hrow
  exact mul_right_cancel₀ hk hrow.symm

private lemma minEigenvalue_diagonal_ge {m : ℕ} [NeZero m] (d : Fin m → ℝ) {c : ℝ}
    (hc : ∀ i : Fin m, c ≤ d i) :
    c ≤ (Matrix.isHermitian_diagonal d).minEigenvalue := by
  rw [(Matrix.isHermitian_diagonal d).minEigenvalue_eq_sInf_range]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := exists_diag_eq_eigenvalue_diagonal d i
  rw [hk]
  exact hc k

private lemma maxEigenvalue_diagonal_le {m : ℕ} [NeZero m] (d : Fin m → ℝ) {C : ℝ}
    (hC : ∀ i : Fin m, d i ≤ C) :
    (Matrix.isHermitian_diagonal d).maxEigenvalue ≤ C := by
  rw [(Matrix.isHermitian_diagonal d).maxEigenvalue_eq_sSup_range]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := exists_diag_eq_eigenvalue_diagonal d i
  rw [hk]
  exact hC k

/-- **Deterministic Weyl perturbation step in Lemma 3 (`\label{prob comparison}`, Section 3.1)**:
if `\mathbf{H}^N` is positive semidefinite with positive diagonal entries, `0 \le \tau < \ell`,
and `\|\mathbf{M}^N_s(\omega)\|_2 \le \frac{\mathrm{Tr}(\mathbf{H}^N)}{N} \tau`, then
`\mathbf{H}^N_s(\omega)` is positive definite (hence invertible) and satisfies
`\mathrm{cond}(\mathbf{H}^N_s(\omega)) \le \frac{L + \tau}{\ell - \tau}`. -/
theorem subsampledHessian_isUnit_and_cond_le_of_offDiag_le {N m : ℕ} [NeZero N] [NeZero m]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef)
    (hdiag : ∀ i : Fin N, 0 < H i i) {τ : ℝ} (hτ_nn : 0 ≤ τ)
    (hτ_lt : τ < diagLowerParam H) (ω : Fin m → Fin N)
    (hM_le : ‖(subsampledOffDiagGram H ω).toEuclideanLin.toContinuousLinearMap‖ ≤
      (H.trace / (N : ℝ)) * τ) :
    IsUnit (subsampledHessian H ω) ∧
      TauCeti.conditionNumber (subsampledHessian H ω).toEuclideanLin.toContinuousLinearMap ≤
        (diagUpperParam H + τ) / (diagLowerParam H - τ) := by
  have htr : 0 < H.trace := Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let Hs := subsampledHessian H ω
  let D := Matrix.diagonal (Matrix.diag Hs)
  let Ms := subsampledOffDiagGram H ω
  have hHs_herm : Hs.IsHermitian := subsampledHessian_isHermitian hH.1 ω
  have hD_herm : D.IsHermitian := Matrix.isHermitian_diagonal (Matrix.diag Hs)
  have hsub : Hs - D = Ms := (subsampledOffDiagGram_def H ω).symm
  have hweyl_min := hHs_herm.abs_minEigenvalue_sub_le_l2_opNorm hD_herm
  have hweyl_max := hHs_herm.abs_maxEigenvalue_sub_le_l2_opNorm hD_herm
  rw [hsub, l2_opNorm_eq_toEuclideanCLM] at hweyl_min hweyl_max
  have hD_min : diagLowerParam H * (H.trace / (N : ℝ)) ≤ hD_herm.minEigenvalue :=
    minEigenvalue_diagonal_ge (Matrix.diag Hs) fun i ↦ by
      simp only [Matrix.diag_apply, Hs, subsampledHessian_apply]
      exact diagLowerParam_le_diag htr (ω i)
  have hD_max : hD_herm.maxEigenvalue ≤ diagUpperParam H * (H.trace / (N : ℝ)) :=
    maxEigenvalue_diagonal_le (Matrix.diag Hs) fun i ↦ by
      simp only [Matrix.diag_apply, Hs, subsampledHessian_apply]
      exact diag_le_diagUpperParam htr (ω i)
  have hmin_ge : (diagLowerParam H - τ) * (H.trace / (N : ℝ)) ≤ hHs_herm.minEigenvalue := by
    have habs := (abs_le.mp hweyl_min).1
    nlinarith
  have hmax_le : hHs_herm.maxEigenvalue ≤ (diagUpperParam H + τ) * (H.trace / (N : ℝ)) := by
    have habs := (abs_le.mp hweyl_max).2
    nlinarith
  have hmin_pos : 0 < hHs_herm.minEigenvalue :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hτ_lt) (div_pos htr hN_pos)) hmin_ge
  have hHs_pd : Hs.PosDef := hHs_herm.posDef_iff_minEigenvalue_pos.mpr hmin_pos
  have hunit : IsUnit Hs := hHs_pd.isUnit
  have hL_nn : 0 ≤ diagUpperParam H :=
    le_trans zero_le_one (one_le_diagUpperParam htr)
  refine ⟨hunit, ?_⟩
  rw [subsampledHessian_conditionNumber_eq hH ω hunit]
  calc hHs_herm.maxEigenvalue / hHs_herm.minEigenvalue
      ≤ ((diagUpperParam H + τ) * (H.trace / (N : ℝ))) /
          ((diagLowerParam H - τ) * (H.trace / (N : ℝ))) :=
        div_le_div₀ (by positivity) hmax_le (mul_pos (sub_pos.mpr hτ_lt) (div_pos htr hN_pos))
          hmin_ge
    _ = (diagUpperParam H + τ) / (diagLowerParam H - τ) := by
        field_simp [htr.ne', hN_pos.ne']

/-- **Lemma 3 (`\label{prob comparison}`, Equation `(19)`)**: under uniform sampling without
replacement (`uniformInjSampleMeasure m N`),
`\mathbb{P}(\mathbf{H}^N_s \text{ invertible} \wedge \mathrm{cond}(\mathbf{H}^N_s) \le
\frac{L + \tau(m)}{\ell - \tau(m)}) \ge \mathbb{P}(\|\mathbf{M}^N_s\|_2 \le
\frac{\mathrm{Tr}(\mathbf{H}^N)}{N} \tau(m))`. -/
theorem prob_conditionNumber_le_ge_prob_offDiag_le {N m : ℕ} [NeZero N] [NeZero m]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef)
    {r : ℕ} (hrank : H.rank ≤ r) (hadm : isAdmissibleSampleSize H r m) :
    (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ≤
            (H.trace / (N : ℝ)) * distortion H r m} ≤
      (uniformInjSampleMeasure m N).real
        {ω : {ω : Fin m → Fin N // Function.Injective ω} |
          IsUnit (subsampledHessian H ω.1) ∧
            TauCeti.conditionNumber (subsampledHessian H ω.1).toEuclideanLin.toContinuousLinearMap ≤
              (diagUpperParam H + distortion H r m) /
                (diagLowerParam H - distortion H r m)} := by
  have hdiag := hadm.2.2.2.2.2.1
  have htau_nn : 0 ≤ distortion H r m := distortion_nonneg hadm
  have htau_lt : distortion H r m < diagLowerParam H :=
    sub_pos.mp (distortion_lt_diagLowerParam_and_ratio_le hH hrank hadm).2.1
  have hmN : m ≤ N := hadm.2.1.trans hadm.2.2.1
  have hprob := isProbabilityMeasure_uniformInjSampleMeasure hmN
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  exact subsampledHessian_isUnit_and_cond_le_of_offDiag_le hH hdiag htau_nn htau_lt ω.1 hω

/-- With-replacement counterpart of Lemma 3 under
`uniformCoordSampleMeasure m N`. -/
theorem prob_conditionNumber_le_ge_prob_offDiag_le_withReplacement {N m : ℕ} [NeZero N] [NeZero m]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef)
    {r : ℕ} (hrank : H.rank ≤ r) (hadm : isAdmissibleSampleSize H r m) :
    (uniformCoordSampleMeasure m N).real
        {ω : Fin m → Fin N |
          ‖(subsampledOffDiagGram H ω).toEuclideanLin.toContinuousLinearMap‖ ≤
            (H.trace / (N : ℝ)) * distortion H r m} ≤
      (uniformCoordSampleMeasure m N).real
        {ω : Fin m → Fin N |
          IsUnit (subsampledHessian H ω) ∧
            TauCeti.conditionNumber (subsampledHessian H ω).toEuclideanLin.toContinuousLinearMap ≤
              (diagUpperParam H + distortion H r m) /
                (diagLowerParam H - distortion H r m)} := by
  have hdiag := hadm.2.2.2.2.2.1
  have htau_nn : 0 ≤ distortion H r m := distortion_nonneg hadm
  have htau_lt : distortion H r m < diagLowerParam H :=
    sub_pos.mp (distortion_lt_diagLowerParam_and_ratio_le hH hrank hadm).2.1
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  exact subsampledHessian_isUnit_and_cond_le_of_offDiag_le hH hdiag htau_nn htau_lt ω hω

end ProbabilityComparison

end Papers.arxiv_2403_05935
