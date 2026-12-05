module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Lutz Kämmerer,
   Kateryna Pozharska, Martin Schäfer, Tino Ullrich, "Exact discretization, tight
   frames and recovery via D-optimal designs", arXiv:2412.02489 (v1),
   https://arxiv.org/abs/2412.02489, DOI: https://doi.org/10.5802/smai-jcm.136.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
public import Papers.arxiv_2412_02489.MercerBasis
public import Papers.arxiv_2412_02489.SamplingRecovery

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Guaranteed and Verifiable Recovery in $L_2(\mu)$ via Mercer RKHS Designs (Theorem 7.1)

This module builds on `Papers.arxiv_2412_02489.MercerBasis` and
`Papers.arxiv_2412_02489.SamplingRecovery` to formalize Theorem 7.1 of Section 7
("Guaranteed and verifiable recovery in $L_2(\mu)$", lines 1424--1456) of Bartel, Kämmerer,
Pozharska, Schäfer, and Ullrich (`arXiv:2412.02489v1`):

1. **Guaranteed $L_2(\mu)$ recovery bound and Gelfand-number comparison
   (Theorem 7.1)**:
   `Papers.arxiv_2412_02489.rkhs_sampling_recovery_bound`, proving
   $$
     \sup_{\|f\|_{H(k)} \le 1} \|f - S^{k,\mu}_{n,N} f\|_{L_2(\mu)}^2
       \le 3 \sum_{m=0}^\infty \sigma_{n+m}^2
       \le 3\, c_n(H(k), C(\Omega))^2
   $$
   with sample count $N \le n^2 + 1$.
2. **Concrete non-degenerate infinite-dimensional Mercer RKHS witness**:
   `Papers.arxiv_2412_02489.exists_mercer_rkhs_recovery_witness` instantiates Theorem 7.1 on
   `UnitAddCircle` with normalized Haar probability measure `AddCircle.haarAddCircle`, Fourier
   eigenfunctions, and singular values $\sigma_j = 2^{-j}$ for every $n \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2412_02489.rkhs_sampling_recovery_bound`,
  `Papers.arxiv_2412_02489.exists_mercer_rkhs_recovery_witness`.

## Source correspondence

`arXiv:2412.02489v1`, Section 7 (lines 1424--1456; see `MercerBasis.lean` for lines 1366--1386
and `SamplingRecovery.lean` for lines 1382--1413):
* Theorem 7.1 (`\label{fast}`, lines 1424--1456):
  `Papers.arxiv_2412_02489.rkhs_sampling_recovery_bound`,
  `Papers.arxiv_2412_02489.exists_mercer_rkhs_recovery_witness`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate InnerProductSpace NNReal

namespace Papers.arxiv_2412_02489

/-! ### Guaranteed $L_2(\mu)$ Recovery Bound & Gelfand Numbers (Theorem 7.1) -/

private lemma hasSum_norm_sq_hilbertBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (f : H) :
    HasSum (fun k : ι ↦ ‖⟪(b k : H), f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by
  have h0 := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner f f)
  have h1 : (fun k : ι ↦ (⟪f, (b k : H)⟫_ℂ * ⟪(b k : H), f⟫_ℂ).re) =
      fun k : ι ↦ ‖⟪(b k : H), f⟫_ℂ‖ ^ 2 := by
    funext k
    rw [← inner_conj_symm f (b k : H), mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have h2 : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  simpa only [Complex.reCLM_apply, h1, h2] using h0

private lemma summable_tail_diag {Ω H : Type*} [TopologicalSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (σ : ℕ → ℝ) (ψ : ℕ → C(Ω, ℂ))
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) (x : Ω) :
    Summable (fun m : ℕ ↦ σ (n + m) ^ 2 * ‖ψ (n + m) x‖ ^ 2) := by
  have hC : Summable (fun j ↦ ((σ j ^ 2 * ‖ψ j x‖ ^ 2 : ℝ) : ℂ)) := by
    refine (hk_mercer x x).summable.congr fun j ↦ ?_
    rw [mul_assoc, Complex.star_def, Complex.mul_conj']
    norm_cast
  have hR := (summable_nat_add_iff n).mpr (Complex.summable_ofReal.mp hC)
  simpa only [Nat.add_comm n] using hR

section Theorem71

variable {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [RKHS ℂ H Ω ℂ]

private noncomputable def mercerTruncProj
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) (f : H) : H :=
  let b := mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
  have hσn := pos_sigma_of_lt_rank H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
  ∑ j : Fin n, ⟪(b ⟨j.1, lt_of_lt_of_le hσn (hσ_anti (Nat.le_of_lt j.2))⟩ : H), f⟫_ℂ •
    (b ⟨j.1, lt_of_lt_of_le hσn (hσ_anti (Nat.le_of_lt j.2))⟩ : H)

private lemma inner_mercerTruncProj_eq
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H)
    (f : H) (k : {k : ℕ // 0 < σ k}) :
    ⟪(mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer k : H),
      mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f⟫_ℂ =
      if k.1 < n then
        ⟪(mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer k : H), f⟫_ℂ
      else 0 := by
  let b := mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
  have hσn := pos_sigma_of_lt_rank H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
  have hj : ∀ j : Fin n, 0 < σ j.1 := fun j ↦
    lt_of_lt_of_le hσn (hσ_anti (Nat.le_of_lt j.2))
  change ⟪(b k : H),
      mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f⟫_ℂ =
      if k.1 < n then ⟪(b k : H), f⟫_ℂ else 0
  simp only [mercerTruncProj, inner_sum, inner_smul_right]
  have hterm : ∀ j : Fin n,
      ⟪(b ⟨j.1, hj j⟩ : H), f⟫_ℂ * ⟪(b k : H), (b ⟨j.1, hj j⟩ : H)⟫_ℂ =
        if k.1 = j.1 then ⟪(b k : H), f⟫_ℂ else 0 := fun j ↦ by
    rw [mul_comm, (orthonormal_iff_ite.mp b.orthonormal k ⟨j.1, hj j⟩)]
    by_cases hkj : k = ⟨j.1, hj j⟩
    · subst hkj; simp
    · have hval : k.1 ≠ j.1 := fun h ↦ hkj (Subtype.ext h)
      simp [hkj, hval]
  change (∑ j : Fin n, ⟪(b ⟨j.1, hj j⟩ : H), f⟫_ℂ * ⟪(b k : H), (b ⟨j.1, hj j⟩ : H)⟫_ℂ) = _
  simp_rw [hterm]
  by_cases hkn : k.1 < n
  · have heq : (∑ j : Fin n, if k.1 = j.1 then ⟪(b k : H), f⟫_ℂ else 0) =
        ∑ j : Fin n, if (⟨k.1, hkn⟩ : Fin n) = j then ⟪(b k : H), f⟫_ℂ else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hkj : (⟨k.1, hkn⟩ : Fin n) = j
      · subst hkj; simp
      · have hval : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
        simp [hkj, hval]
    simp only [hkn, ↓reduceIte]
    rw [heq]
    simp
  · simp only [hkn, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : k.1 ≠ j.1 := fun h ↦ hkn (h ▸ j.2)
    simp only [hne, ↓reduceIte]

private lemma samplingRecoveryContinuous_mercerTruncProj
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) (f : H) :
    samplingRecoveryContinuous H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
      (mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f) =
      rkhsToContinuousMap H hk_cont
        (mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f) := by
  let d := recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
  let A := recoverySystemMatrix n d.1 d.2 (recoveryDensity H μ σ ψ n) ψ
  have hA := conjTranspose_mul_recoverySystemMatrix_eq_one hk_cont μ σ hσ_nonneg hσ_anti
    hσ_sum ψ hψ_orth hk_mercer hn
  let b := mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
  have hσn := pos_sigma_of_lt_rank H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
  have hj : ∀ j : Fin n, 0 < σ j.1 := fun j ↦
    lt_of_lt_of_le hσn (hσ_anti (Nat.le_of_lt j.2))
  let c : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦
    ⟪(b ⟨j.1, hj j⟩ : H), f⟫_ℂ * (σ j.1 : ℂ)
  have hpn_eq : rkhsToContinuousMap H hk_cont
      (mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f) =
      eigenSynthesisContinuous n ψ c := by
    ext x
    rw [rkhsToContinuousMap_apply, eigenSynthesisContinuous_apply]
    dsimp only [mercerTruncProj, c]
    rw [← RKHS.eval_apply (H := H) x, map_sum]
    simp only [map_smul, RKHS.eval_apply, smul_eq_mul,
      mercerHilbertBasis_apply H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hvec : adjointSystemMulMap A
      (weightedRescaleMap d.2 (recoveryDensity H μ σ ψ n) d.1
        (samplingMap d.1 (eigenSynthesisContinuous n ψ c))) = c := by
    ext j
    simp only [adjointSystemMulMap_apply, weightedRescaleMap_apply, samplingMap_apply,
      eigenSynthesisContinuous_apply]
    have hswap : ∑ i, star (A i j) *
        (((Real.sqrt (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) : ℝ) : ℂ) *
          ∑ l : Fin n, c l * (ψ l.1) (d.1 i)) =
        ∑ l : Fin n, (∑ i, Aᴴ j i * A i l) * c l := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [A, Matrix.conjTranspose_apply, recoverySystemMatrix_apply]
      ring
    rw [hswap]
    have hmul : ∀ l : Fin n, (∑ i, Aᴴ j i * A i l) * c l = (Aᴴ * A) j l * c l := fun l ↦ by
      rw [Matrix.mul_apply]
    have hA' : Aᴴ * A = 1 := hA
    simp_rw [hmul, hA', Matrix.one_apply]
    simp
  dsimp only [d, A] at hvec
  rw [samplingRecoveryContinuous_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hpn_eq, hvec]

private lemma integral_sub_mercerTruncProj_mul_star
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) (f : H) (j : Fin n) :
    ∫ y, (f - mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f) y *
        star (ψ j.1 y) ∂μ = 0 := by
  let b := mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
  have hσn := pos_sigma_of_lt_rank H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
  have hj_pos : 0 < σ j.1 := lt_of_lt_of_le hσn (hσ_anti (Nat.le_of_lt j.2))
  let g := f - mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f
  have hin := inner_mercerHilbertBasis_eq H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
    ⟨j.1, hj_pos⟩ g
  have hinner0 : ⟪(b ⟨j.1, hj_pos⟩ : H), g⟫_ℂ = 0 := by
    change ⟪(b ⟨j.1, hj_pos⟩ : H),
      f - mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f⟫_ℂ = 0
    rw [inner_sub_right,
      inner_mercerTruncProj_eq hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f
        ⟨j.1, hj_pos⟩]
    dsimp only [b]
    simp only [j.2, ↓reduceIte, sub_self]
  rw [hinner0] at hin
  have hσ_ne : (σ j.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj_pos.ne'
  calc
    ∫ y, g y * star (ψ j.1 y) ∂μ
        = (σ j.1 : ℂ) * (((σ j.1 : ℂ)⁻¹) * ∫ y, g y * star (ψ j.1 y) ∂μ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hσ_ne, one_mul]
    _ = (σ j.1 : ℂ) * 0 := by rw [← hin]
    _ = 0 := mul_zero _

private lemma norm_sub_mercerTruncProj_sq_le
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) (f : H) :
    ‖continuousToLpMap μ (rkhsToContinuousMap H hk_cont
      (f - mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f))‖ ^ 2 ≤
      σ n ^ 2 * ‖f‖ ^ 2 := by
  rw [← integral_norm_sq_eq_norm_sq_continuousToLpMap]
  simp only [rkhsToContinuousMap_apply]
  let g := f - mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f
  rw [integral_norm_sq_rkhs H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer g]
  let b := mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
  have hsum_f := hasSum_norm_sq_hilbertBasis b f
  have hsum_rhs : HasSum (fun k : {k : ℕ // 0 < σ k} ↦ σ n ^ 2 * ‖⟪(b k : H), f⟫_ℂ‖ ^ 2)
      (σ n ^ 2 * ‖f‖ ^ 2) :=
    hsum_f.mul_left (σ n ^ 2)
  have hsum_lhs : Summable (fun k : {k : ℕ // 0 < σ k} ↦ σ k.1 ^ 2 * ‖⟪(b k : H), g⟫_ℂ‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      ((hσ_sum.subtype _).mul_right (‖g‖ ^ 2))
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (b k : H) g
    rw [b.orthonormal.1 k, one_mul] at hcs
    exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  refine hasSum_le (fun k ↦ ?_) hsum_lhs.hasSum hsum_rhs
  have hinner_g : ⟪(b k : H), g⟫_ℂ = if k.1 < n then 0 else ⟪(b k : H), f⟫_ℂ := by
    change ⟪(b k : H),
      f - mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f⟫_ℂ = _
    rw [inner_sub_right,
      inner_mercerTruncProj_eq hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f k]
    split_ifs with hkn
    · exact sub_self _
    · exact sub_zero _
  rw [hinner_g]
  split_ifs with hkn
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · have hnk : n ≤ k.1 := not_lt.mp hkn
    have hσ_le : σ k.1 ^ 2 ≤ σ n ^ 2 :=
      pow_le_pow_left₀ (hσ_nonneg k.1) (hσ_anti hnk) 2
    exact mul_le_mul_of_nonneg_right hσ_le (sq_nonneg _)

private lemma pointwise_sub_mercerTruncProj_sq_le
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) (f : H) (x : Ω) :
    ‖(f - mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f) x‖ ^ 2 ≤
      ‖f‖ ^ 2 * ∑' m : ℕ, σ (n + m) ^ 2 * ‖ψ (n + m) x‖ ^ 2 := by
  let b := mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
  let g := f - mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f
  have hg_hasSum : HasSum (fun k : {k : ℕ // 0 < σ k} ↦
      (σ k.1 : ℂ) * ψ k.1 x * ⟪(b k : H), g⟫_ℂ) (g x) := by
    have h1 := (b.hasSum_repr g).mapL (RKHS.eval H x)
    rw [RKHS.eval_apply (H := H) x g] at h1
    refine h1.congr_fun fun k ↦ ?_
    rw [RKHS.eval_apply (H := H) x, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      b.repr_apply_apply, mercerHilbertBasis_apply]
    ring
  have hsum_f := hasSum_norm_sq_hilbertBasis b f
  have htail_sum := summable_tail_diag (H := H) σ ψ hk_mercer n x
  have hfin_bound : ∀ s : Finset {k : ℕ // 0 < σ k},
      ‖∑ k ∈ s, (σ k.1 : ℂ) * ψ k.1 x * ⟪(b k : H), g⟫_ℂ‖ ^ 2 ≤
        ‖f‖ ^ 2 * ∑' m : ℕ, σ (n + m) ^ 2 * ‖ψ (n + m) x‖ ^ 2 := fun s ↦ by
    let s' := s.filter (fun k ↦ n ≤ k.1)
    have hsum_filt : ∑ k ∈ s, (σ k.1 : ℂ) * ψ k.1 x * ⟪(b k : H), g⟫_ℂ =
        ∑ k ∈ s', (σ k.1 : ℂ) * ψ k.1 x * ⟪(b k : H), f⟫_ℂ := by
      have hsub : ∀ k ∈ s, (σ k.1 : ℂ) * ψ k.1 x * ⟪(b k : H), g⟫_ℂ =
          if n ≤ k.1 then (σ k.1 : ℂ) * ψ k.1 x * ⟪(b k : H), f⟫_ℂ else 0 := fun k _ ↦ by
        have hinner_g : ⟪(b k : H), g⟫_ℂ = if k.1 < n then 0 else ⟪(b k : H), f⟫_ℂ := by
          change ⟪(b k : H),
            f - mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f⟫_ℂ =
            _
          rw [inner_sub_right,
            inner_mercerTruncProj_eq hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f
              k]
          split_ifs with hkn
          · exact sub_self _
          · exact sub_zero _
        rw [hinner_g]
        split_ifs with h1 h2
        · omega
        · exact mul_zero _
        · rfl
        · omega
      rw [Finset.sum_congr rfl hsub, Finset.sum_filter]
    rw [hsum_filt]
    have hnorm_sum : ‖∑ k ∈ s', (σ k.1 : ℂ) * ψ k.1 x * ⟪(b k : H), f⟫_ℂ‖ ≤
        ∑ k ∈ s', (σ k.1 * ‖ψ k.1 x‖) * ‖⟪(b k : H), f⟫_ℂ‖ := by
      refine (norm_sum_le s' _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg k.2.le]
    have hsq1 : ‖∑ k ∈ s', (σ k.1 : ℂ) * ψ k.1 x * ⟪(b k : H), f⟫_ℂ‖ ^ 2 ≤
        (∑ k ∈ s', (σ k.1 * ‖ψ k.1 x‖) * ‖⟪(b k : H), f⟫_ℂ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
    have hcs : (∑ k ∈ s', (σ k.1 * ‖ψ k.1 x‖) * ‖⟪(b k : H), f⟫_ℂ‖) ^ 2 ≤
        (∑ k ∈ s', (σ k.1 * ‖ψ k.1 x‖) ^ 2) * (∑ k ∈ s', ‖⟪(b k : H), f⟫_ℂ‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s'
        (fun k ↦ σ k.1 * ‖ψ k.1 x‖) (fun k ↦ ‖⟪(b k : H), f⟫_ℂ‖)
    have hpart1 : ∑ k ∈ s', (σ k.1 * ‖ψ k.1 x‖) ^ 2 ≤
        ∑' m : ℕ, σ (n + m) ^ 2 * ‖ψ (n + m) x‖ ^ 2 := by
      have hinj : ∀ a ∈ s', ∀ c ∈ s', a.1 - n = c.1 - n → a = c := fun a ha c hc hac ↦ by
        have ha_n : n ≤ a.1 := (Finset.mem_filter.mp ha).2
        have hc_n : n ≤ c.1 := (Finset.mem_filter.mp hc).2
        exact Subtype.ext (by omega)
      have hsum_img : ∑ k ∈ s', (σ k.1 * ‖ψ k.1 x‖) ^ 2 =
          ∑ m ∈ s'.image (fun k ↦ k.1 - n), σ (n + m) ^ 2 * ‖ψ (n + m) x‖ ^ 2 := by
        symm
        rw [Finset.sum_image (fun a ha c hc hac ↦ hinj a ha c hc hac)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_n : n ≤ k.1 := (Finset.mem_filter.mp hk).2
        rw [Nat.add_sub_cancel' hk_n, ← mul_pow]
      rw [hsum_img]
      exact htail_sum.sum_le_tsum _ fun m _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hpart2 : ∑ k ∈ s', ‖⟪(b k : H), f⟫_ℂ‖ ^ 2 ≤ ‖f‖ ^ 2 :=
      (hsum_f.summable.sum_le_tsum s' (fun _ _ ↦ sq_nonneg _)).trans_eq hsum_f.tsum_eq
    have hprod := mul_le_mul hpart1 hpart2
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith [hsq1, hcs, hprod]
  exact le_of_tendsto (hg_hasSum.norm.pow 2) (Filter.Eventually.of_forall hfin_bound)

private lemma rank_orthogonalComplement_topologicalClosure_le
    {M : Submodule ℂ H} {n : ℕ} (hM : Module.rank ℂ (H ⧸ M) ≤ n) :
    Module.rank ℂ (M.topologicalClosureᗮ) ≤ n := by
  let K := M.topologicalClosure
  have : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  let φ : Kᗮ →ₗ[ℂ] H ⧸ K := K.mkQ.comp Kᗮ.subtype
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ⟨v, hv⟩ hker
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hker
      exact Subtype.ext (Submodule.disjoint_def.mp K.isCompl_orthogonal.disjoint v hker hv)
    · intro q
      obtain ⟨v, rfl⟩ := K.mkQ_surjective q
      refine ⟨Kᗮ.orthogonalProjectionOnto v, ?_⟩
      change K.mkQ (Kᗮ.starProjection v) = K.mkQ v
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hsub : Kᗮ.starProjection v - v = -K.starProjection v := by
        have hadd := K.starProjection_add_starProjection_orthogonal v
        nth_rw 2 [← hadd]
        abel
      rw [hsub]
      exact K.neg_mem (K.orthogonalProjectionOnto v).2
  have heq : Module.rank ℂ Kᗮ = Module.rank ℂ (H ⧸ K) :=
    (LinearEquiv.ofBijective φ hbij).rank_eq
  have hfac : Module.rank ℂ (H ⧸ K) ≤ Module.rank ℂ (H ⧸ M) :=
    LinearMap.rank_le_of_surjective _ (Submodule.factor_surjective M.le_topologicalClosure)
  exact heq.trans_le (hfac.trans hM)

private lemma sum_orthogonal_mercerBasis_le_of_finite
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (K : Submodule ℂ H) [CompleteSpace K] [Module.Finite ℂ Kᗮ]
    (L : Finset {j : ℕ // 0 < σ j}) :
    ∑ l ∈ L, (1 - ‖K.starProjection
        (mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer l : H)‖ ^ 2) ≤
      (Module.finrank ℂ Kᗮ : ℝ) := by
  let b := mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
  let r := Module.finrank ℂ Kᗮ
  let e := stdOrthonormalBasis ℂ Kᗮ
  have hterm : ∀ l : {j : ℕ // 0 < σ j},
      1 - ‖K.starProjection (b l : H)‖ ^ 2 =
        ∑ k : Fin r, ‖⟪(b l : H), (e k : H)⟫_ℂ‖ ^ 2 := fun l ↦ by
    have hb_norm : ‖(b l : H)‖ = 1 := b.orthonormal.1 l
    have hpyth := K.norm_sq_eq_add_norm_sq_starProjection (b l : H)
    rw [hb_norm, one_pow] at hpyth
    have hq_sq : 1 - ‖K.starProjection (b l : H)‖ ^ 2 = ‖Kᗮ.starProjection (b l : H)‖ ^ 2 := by
      linarith
    let q : Kᗮ := Kᗮ.orthogonalProjectionOnto (b l : H)
    have hq_norm : ‖q‖ ^ 2 = ∑ k : Fin r, ‖⟪e k, q⟫_ℂ‖ ^ 2 := by
      have h0 := congrArg Complex.re (e.sum_inner_mul_inner q q)
      have hlhs : (∑ k : Fin r, ⟪q, e k⟫_ℂ * ⟪e k, q⟫_ℂ).re =
          ∑ k : Fin r, ‖⟪e k, q⟫_ℂ‖ ^ 2 := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← inner_conj_symm q (e k), mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      have hrhs : (⟪q, q⟫_ℂ).re = ‖q‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [hlhs, hrhs] at h0
      exact h0.symm
    have hq_coe : ‖q‖ = ‖Kᗮ.starProjection (b l : H)‖ := rfl
    rw [hq_sq, ← hq_coe, hq_norm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_orth : ⟪e k, q⟫_ℂ = ⟪(e k : H), Kᗮ.starProjection (b l : H)⟫_ℂ := rfl
    have hproj : ⟪(e k : H), Kᗮ.starProjection (b l : H)⟫_ℂ = ⟪(e k : H), (b l : H)⟫_ℂ := by
      rw [← Kᗮ.inner_starProjection_left_eq_right (e k : H) (b l : H),
        Kᗮ.starProjection_eq_self_iff.mpr (e k).2]
    rw [hk_orth, hproj, ← inner_conj_symm, Complex.norm_conj]
  change ∑ l ∈ L, (1 - ‖K.starProjection (b l : H)‖ ^ 2) ≤ (r : ℝ)
  simp_rw [hterm]
  rw [Finset.sum_comm]
  calc
    ∑ k : Fin r, ∑ l ∈ L, ‖⟪(b l : H), (e k : H)⟫_ℂ‖ ^ 2
        ≤ ∑ k : Fin r, ‖(e k : H)‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hsum_ek := hasSum_norm_sq_hilbertBasis b (e k : H)
          exact (hsum_ek.summable.sum_le_tsum L (fun _ _ ↦ sq_nonneg _)).trans_eq hsum_ek.tsum_eq
    _ = (r : ℝ) := by
          have he1 : ∀ k : Fin r, ‖(e k : H)‖ ^ 2 = 1 := fun k ↦ by
            have hn : ‖e k‖ = 1 := e.orthonormal.1 k
            rw [Submodule.norm_coe, hn, one_pow]
          simp [he1]

private lemma sum_proj_mercerBasis_le
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (M K : Submodule ℂ H) (hK : K = M.topologicalClosure) [CompleteSpace K]
    (L : Finset {j : ℕ // 0 < σ j}) :
    ∑ l ∈ L, σ l.1 ^ 2 * ‖K.starProjection
        (mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer l : H)‖ ^ 2 ≤
      ‖rkhsToContinuousMap H hk_cont ∘L M.subtypeL‖ ^ 2 := by
  let b := mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
  let T := rkhsToContinuousMap H hk_cont
  let c := ‖T ∘L M.subtypeL‖
  have hMK : M ≤ K := hK ▸ M.le_topologicalClosure
  have hp_norm : ∀ x : Ω, ‖K.starProjection (RKHS.kerFun H x 1)‖ ≤ c := fun x ↦ by
    let p_x := K.starProjection (RKHS.kerFun H x 1)
    by_cases hp0 : p_x = 0
    · change ‖p_x‖ ≤ c
      rw [hp0, norm_zero]
      exact norm_nonneg _
    · have hp_pos : 0 < ‖p_x‖ := norm_pos_iff.mpr hp0
      have hM_bound : ∀ u ∈ M, ‖⟪p_x, u⟫_ℂ‖ ≤ c * ‖u‖ := fun u hu ↦ by
        have hPu : K.starProjection u = u := K.starProjection_eq_self_iff.mpr (hMK hu)
        have hin : ⟪p_x, u⟫_ℂ = u x := by
          dsimp only [p_x]
          rw [K.inner_starProjection_left_eq_right, hPu, RKHS.kerFun_inner, RCLike.inner_apply,
            map_one, mul_one]
        rw [hin]
        have hT : u x = ((T ∘L M.subtypeL) ⟨u, hu⟩) x :=
          (rkhsToContinuousMap_apply H hk_cont u x).symm
        rw [hT]
        calc
          ‖((T ∘L M.subtypeL) ⟨u, hu⟩) x‖
              ≤ ‖(T ∘L M.subtypeL) ⟨u, hu⟩‖ := ContinuousMap.norm_coe_le_norm _ x
          _ ≤ c * ‖(⟨u, hu⟩ : M)‖ := (T ∘L M.subtypeL).le_opNorm _
          _ = c * ‖u‖ := rfl
      have hclosed : IsClosed {u : H | ‖⟪p_x, u⟫_ℂ‖ ≤ c * ‖u‖} :=
        isClosed_le (continuous_const.inner continuous_id).norm
          (continuous_const.mul continuous_norm)
      have hp_cl : p_x ∈ closure (M : Set H) := by
        have hmem : p_x ∈ K := (K.orthogonalProjectionOnto _).2
        rw [hK] at hmem
        rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
      have hpx_bound : ‖⟪p_x, p_x⟫_ℂ‖ ≤ c * ‖p_x‖ :=
        hclosed.closure_subset_iff.mpr hM_bound hp_cl
      have hself : ‖⟪p_x, p_x⟫_ℂ‖ = ‖p_x‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [hself, sq] at hpx_bound
      exact le_of_mul_le_mul_right hpx_bound hp_pos
  have hfin_J : ∀ J : Finset {j : ℕ // 0 < σ j},
      ∑ l ∈ L, σ l.1 ^ 2 * ∑ j ∈ J, ‖⟪(b j : H), K.starProjection (b l : H)⟫_ℂ‖ ^ 2 ≤ c ^ 2 := by
    intro J
    have hswap :
        ∑ l ∈ L, σ l.1 ^ 2 * ∑ j ∈ J, ‖⟪(b j : H), K.starProjection (b l : H)⟫_ℂ‖ ^ 2 =
          ∑ j ∈ J, ∑ l ∈ L, σ l.1 ^ 2 * ‖⟪(b l : H), K.starProjection (b j : H)⟫_ℂ‖ ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hsym : ‖⟪(b j : H), K.starProjection (b l : H)⟫_ℂ‖ =
          ‖⟪(b l : H), K.starProjection (b j : H)⟫_ℂ‖ := by
        rw [← K.inner_starProjection_left_eq_right (b j : H) (b l : H), ← inner_conj_symm,
          Complex.norm_conj]
      rw [hsym]
    have hle_int : ∀ j : {j : ℕ // 0 < σ j},
        ∑ l ∈ L, σ l.1 ^ 2 * ‖⟪(b l : H), K.starProjection (b j : H)⟫_ℂ‖ ^ 2 ≤
          ∫ x, ‖(K.starProjection (b j : H)) x‖ ^ 2 ∂μ := fun j ↦ by
      rw [integral_norm_sq_rkhs H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer]
      have hsum_j : Summable (fun l : {j : ℕ // 0 < σ j} ↦
          σ l.1 ^ 2 * ‖⟪(b l : H), K.starProjection (b j : H)⟫_ℂ‖ ^ 2) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (fun l ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          ((hσ_sum.subtype _).mul_right (‖K.starProjection (b j : H)‖ ^ 2))
        have hcs := norm_inner_le_norm (𝕜 := ℂ) (b l : H) (K.starProjection (b j : H))
        rw [b.orthonormal.1 l, one_mul] at hcs
        exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
      exact hsum_j.sum_le_tsum L fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hint_J : ∑ j ∈ J, ∫ x, ‖(K.starProjection (b j : H)) x‖ ^ 2 ∂μ ≤ c ^ 2 := by
      have hi_j : ∀ j ∈ J, Integrable (fun x : Ω ↦ ‖(K.starProjection (b j : H)) x‖ ^ 2) μ :=
        fun j _ ↦ ((RKHS.continuous_of_continuous_kernel hk_cont
          (K.starProjection (b j : H))).norm.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [← integral_finsetSum J hi_j]
      have hpt_le : ∀ x : Ω, ∑ j ∈ J, ‖(K.starProjection (b j : H)) x‖ ^ 2 ≤ c ^ 2 := fun x ↦ by
        have hterm_eq : ∀ j : {j : ℕ // 0 < σ j},
            ‖(K.starProjection (b j : H)) x‖ ^ 2 =
              ‖⟪(b j : H), K.starProjection (RKHS.kerFun H x 1)⟫_ℂ‖ ^ 2 := fun j ↦ by
          have hin : ⟪(b j : H), K.starProjection (RKHS.kerFun H x 1)⟫_ℂ =
              star ((K.starProjection (b j : H)) x) := by
            rw [← K.inner_starProjection_left_eq_right, RKHS.inner_kerFun, RCLike.inner_apply,
              one_mul, Complex.star_def]
          rw [hin, norm_star]
        simp_rw [hterm_eq]
        have hsum_px := hasSum_norm_sq_hilbertBasis b (K.starProjection (RKHS.kerFun H x 1))
        have hbes := (hsum_px.summable.sum_le_tsum J (fun _ _ ↦ sq_nonneg _)).trans_eq
          hsum_px.tsum_eq
        exact hbes.trans (pow_le_pow_left₀ (norm_nonneg _) (hp_norm x) 2)
      have hi_sum : Integrable (fun x : Ω ↦ ∑ j ∈ J, ‖(K.starProjection (b j : H)) x‖ ^ 2) μ :=
        integrable_finsetSum J hi_j
      have hmono := integral_mono hi_sum (integrable_const (c ^ 2)) hpt_le
      simpa using hmono
    exact hswap.trans_le ((Finset.sum_le_sum fun j _ ↦ hle_int j).trans hint_J)
  have hlim : Filter.Tendsto (fun J : Finset {j : ℕ // 0 < σ j} ↦
      ∑ l ∈ L, σ l.1 ^ 2 * ∑ j ∈ J, ‖⟪(b j : H), K.starProjection (b l : H)⟫_ℂ‖ ^ 2)
      Filter.atTop
      (nhds (∑ l ∈ L, σ l.1 ^ 2 * ‖K.starProjection (b l : H)‖ ^ 2)) :=
    tendsto_finsetSum L fun l _ ↦
      Filter.Tendsto.const_mul (σ l.1 ^ 2)
        (hasSum_norm_sq_hilbertBasis b (K.starProjection (b l : H)))
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hfin_J)

private lemma sum_antitone_weighted_le {σ w : ℕ → ℝ} (hσ_nonneg : ∀ j, 0 ≤ σ j)
    (hσ_anti : Antitone σ) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_le_one : ∀ j, w j ≤ 1) (n : ℕ) {C : ℝ}
    (hw_sum_compl : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 - w j) ≤ (n : ℝ))
    (hw_weighted : ∀ N : ℕ, ∑ j ∈ Finset.range N, σ j ^ 2 * w j ≤ C) :
    ∑' m : ℕ, σ (n + m) ^ 2 ≤ C := by
  have htail_sum : Summable (fun m : ℕ ↦ σ (n + m) ^ 2) := by
    simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr hσ_sum
  have hpart : ∀ M : ℕ, ∑ m ∈ Finset.range M, σ (n + m) ^ 2 ≤ C := fun M ↦ by
    have hIco : ∑ m ∈ Finset.range M, σ (n + m) ^ 2 = ∑ j ∈ Finset.Ico n (n + M), σ j ^ 2 := by
      have h1 := Finset.sum_Ico_eq_sum_range (fun j ↦ σ j ^ 2) n (n + M)
      simpa only [Nat.add_sub_cancel_left] using h1.symm
    rw [hIco]
    have hsplit : ∑ j ∈ Finset.Ico n (n + M), σ j ^ 2 =
        ∑ j ∈ Finset.Ico n (n + M), σ j ^ 2 * w j +
          ∑ j ∈ Finset.Ico n (n + M), σ j ^ 2 * (1 - w j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hupper : ∑ j ∈ Finset.Ico n (n + M), σ j ^ 2 * (1 - w j) ≤
        σ n ^ 2 * ∑ j ∈ Finset.Ico n (n + M), (1 - w j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hnj : n ≤ j := (Finset.mem_Ico.mp hj).1
      have hσ_le : σ j ^ 2 ≤ σ n ^ 2 :=
        pow_le_pow_left₀ (hσ_nonneg j) (hσ_anti hnj) 2
      exact mul_le_mul_of_nonneg_right hσ_le (sub_nonneg.mpr (hw_le_one j))
    have hcompl_add : ∑ j ∈ Finset.range n, (1 - w j) +
        ∑ j ∈ Finset.Ico n (n + M), (1 - w j) =
        ∑ j ∈ Finset.range (n + M), (1 - w j) :=
      Finset.sum_range_add_sum_Ico (fun j ↦ 1 - w j) (Nat.le_add_right n M)
    have hcompl_le : ∑ j ∈ Finset.Ico n (n + M), (1 - w j) ≤
        (n : ℝ) - ∑ j ∈ Finset.range n, (1 - w j) := by
      linarith [hw_sum_compl (n + M)]
    have hsub_eq : (n : ℝ) - ∑ j ∈ Finset.range n, (1 - w j) =
        ∑ j ∈ Finset.range n, w j := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    have hlower : σ n ^ 2 * ∑ j ∈ Finset.range n, w j ≤
        ∑ j ∈ Finset.range n, σ j ^ 2 * w j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjn : j ≤ n := (Finset.mem_range.mp hj).le
      have hσ_le : σ n ^ 2 ≤ σ j ^ 2 :=
        pow_le_pow_left₀ (hσ_nonneg n) (hσ_anti hjn) 2
      exact mul_le_mul_of_nonneg_right hσ_le (hw_nonneg j)
    have hw_add : ∑ j ∈ Finset.range n, σ j ^ 2 * w j +
        ∑ j ∈ Finset.Ico n (n + M), σ j ^ 2 * w j =
        ∑ j ∈ Finset.range (n + M), σ j ^ 2 * w j :=
      Finset.sum_range_add_sum_Ico (fun j ↦ σ j ^ 2 * w j) (Nat.le_add_right n M)
    calc
      ∑ j ∈ Finset.Ico n (n + M), σ j ^ 2
          = ∑ j ∈ Finset.Ico n (n + M), σ j ^ 2 * w j +
              ∑ j ∈ Finset.Ico n (n + M), σ j ^ 2 * (1 - w j) := hsplit
      _ ≤ ∑ j ∈ Finset.Ico n (n + M), σ j ^ 2 * w j +
            σ n ^ 2 * ∑ j ∈ Finset.Ico n (n + M), (1 - w j) := by linarith [hupper]
      _ ≤ ∑ j ∈ Finset.Ico n (n + M), σ j ^ 2 * w j +
            σ n ^ 2 * ∑ j ∈ Finset.range n, w j := by
            nlinarith [sq_nonneg (σ n), hcompl_le, hsub_eq]
      _ ≤ ∑ j ∈ Finset.Ico n (n + M), σ j ^ 2 * w j +
            ∑ j ∈ Finset.range n, σ j ^ 2 * w j := by linarith [hlower]
      _ = ∑ j ∈ Finset.range (n + M), σ j ^ 2 * w j := by linarith [hw_add]
      _ ≤ C := hw_weighted (n + M)
  exact le_of_tendsto htail_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart)

private lemma tail_sum_sigma_sq_le_of_rank_le
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (M : Submodule ℂ H) {n : ℕ} (hM : Module.rank ℂ (H ⧸ M) ≤ n) :
    ∑' m : ℕ, σ (n + m) ^ 2 ≤ ‖rkhsToContinuousMap H hk_cont ∘L M.subtypeL‖ ^ 2 := by
  classical
  let K := M.topologicalClosure
  have : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  have hrank_perp : Module.rank ℂ Kᗮ ≤ n := rank_orthogonalComplement_topologicalClosure_le hM
  have : Module.Finite ℂ Kᗮ :=
    Module.rank_lt_aleph0_iff.mp (hrank_perp.trans_lt (Cardinal.natCast_lt_aleph0))
  have hfinrank_le : (Module.finrank ℂ Kᗮ : ℝ) ≤ n := by
    have hnat : Module.finrank ℂ Kᗮ ≤ n := by
      have hcard : (Module.finrank ℂ Kᗮ : Cardinal) ≤ n := by
        rwa [Module.finrank_eq_rank]
      exact Nat.cast_le.mp hcard
    exact Nat.cast_le.mpr hnat
  let b := mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
  let w : ℕ → ℝ := fun j ↦ if h : 0 < σ j then ‖K.starProjection (b ⟨j, h⟩ : H)‖ ^ 2 else 1
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by
    by_cases h : 0 < σ j
    · simp only [w, h, ↓reduceDIte]; exact sq_nonneg _
    · simp only [w, h, ↓reduceDIte]; norm_num
  have hw_le1 : ∀ j, w j ≤ 1 := fun j ↦ by
    by_cases h : 0 < σ j
    · simp only [w, h, ↓reduceDIte]
      have hnorm : ‖K.starProjection (b ⟨j, h⟩ : H)‖ ≤ 1 :=
        (K.norm_starProjection_apply_le _).trans_eq (b.orthonormal.1 ⟨j, h⟩)
      exact sq_le_one_iff₀ (norm_nonneg _) |>.mpr hnorm
    · simp only [w, h, ↓reduceDIte]
      exact le_rfl
  have hw_compl : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 - w j) ≤ (n : ℝ) := fun N ↦ by
    let L_N : Finset {j : ℕ // 0 < σ j} := (Finset.range N).subtype (fun j ↦ 0 < σ j)
    have hsum_eq : ∑ j ∈ Finset.range N, (1 - w j) =
        ∑ l ∈ L_N, (1 - ‖K.starProjection (b l : H)‖ ^ 2) := by
      have hfilt : ∑ j ∈ Finset.range N, (1 - w j) =
          ∑ j ∈ (Finset.range N).filter (fun j ↦ 0 < σ j), (1 - w j) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : 0 < σ j
        · simp only [h, ↓reduceIte]
        · simp [w, h]
      rw [hfilt, ← Finset.subtype_map (p := fun j ↦ 0 < σ j) (s := Finset.range N),
        Finset.sum_map]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [w, Function.Embedding.coe_subtype, l.2, ↓reduceDIte]
    rw [hsum_eq]
    exact (sum_orthogonal_mercerBasis_le_of_finite hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
      K L_N).trans hfinrank_le
  have hw_weighted : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, σ j ^ 2 * w j ≤ ‖rkhsToContinuousMap H hk_cont ∘L M.subtypeL‖ ^ 2 :=
    fun N ↦ by
    let L_N : Finset {j : ℕ // 0 < σ j} := (Finset.range N).subtype (fun j ↦ 0 < σ j)
    have hsum_eq : ∑ j ∈ Finset.range N, σ j ^ 2 * w j =
        ∑ l ∈ L_N, σ l.1 ^ 2 * ‖K.starProjection (b l : H)‖ ^ 2 := by
      have hfilt : ∑ j ∈ Finset.range N, σ j ^ 2 * w j =
          ∑ j ∈ (Finset.range N).filter (fun j ↦ 0 < σ j), σ j ^ 2 * w j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : 0 < σ j
        · simp only [h, ↓reduceIte]
        · have hj0 : σ j = 0 := le_antisymm (not_lt.mp h) (hσ_nonneg j)
          simp [hj0]
      rw [hfilt, ← Finset.subtype_map (p := fun j ↦ 0 < σ j) (s := Finset.range N),
        Finset.sum_map]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [w, Function.Embedding.coe_subtype, l.2, ↓reduceDIte]
    rw [hsum_eq]
    exact sum_proj_mercerBasis_le hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer M K rfl L_N
  exact sum_antitone_weighted_le hσ_nonneg hσ_anti hσ_sum hw_nn hw_le1 n hw_compl hw_weighted

private lemma tail_sum_sigma_sq_le_gelfandNumber_sq
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) :
    ∑' m : ℕ, σ (n + m) ^ 2 ≤ ((rkhsToContinuousMap H hk_cont).gelfandNumber n : ℝ) ^ 2 := by
  let S_n := ∑' m : ℕ, σ (n + m) ^ 2
  have hSn_nn : 0 ≤ S_n := tsum_nonneg fun _ ↦ sq_nonneg _
  let r : ℝ≥0 := ⟨Real.sqrt S_n, Real.sqrt_nonneg S_n⟩
  have hr_le : r ≤ (rkhsToContinuousMap H hk_cont).gelfandNumber n := by
    rw [ContinuousLinearMap.le_gelfandNumber_iff]
    intro M hM
    have hbound := tail_sum_sigma_sq_le_of_rank_le hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth
      hk_mercer M hM
    change Real.sqrt S_n ≤ ‖rkhsToContinuousMap H hk_cont ∘L M.subtypeL‖
    rw [← Real.sqrt_sq (norm_nonneg (rkhsToContinuousMap H hk_cont ∘L M.subtypeL))]
    exact Real.sqrt_le_sqrt hbound
  have hr_coe : Real.sqrt S_n ≤ ((rkhsToContinuousMap H hk_cont).gelfandNumber n : ℝ) := hr_le
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg S_n) hr_coe 2
  rwa [Real.sq_sqrt hSn_nn] at hsq

end Theorem71

/-- **Guaranteed and verifiable $L_2(\mu)$ recovery bound and Gelfand-number comparison
(Theorem 7.1)**: for a compact topological space `Ω` with Borel probability
measure `μ`, a continuous Mercer kernel `k` with `L_2(μ)`-orthonormal eigenfunctions `ψ` and
nonincreasing singular values `σ ≥ 0`, and `n < Module.rank ℂ H`:
1. the sample count satisfies `N ≤ n ^ 2 + 1`;
2. every `f : H` with `‖f‖ ≤ 1` satisfies
   `‖continuousToLpMap μ (rkhsToContinuousMap H hk_cont f) - S f‖ ^ 2 ≤ 3 * ∑' m, σ (n + m) ^ 2`;
3. the unit-ball supremum `⨆ f : {f : H // ‖f‖ ≤ 1}, ...` is bounded by `3 * ∑' m, σ (n + m) ^ 2`;
4. the tail bound satisfies `3 * ∑' m, σ (n + m) ^ 2 ≤ 3 * c_n(I_{HC}) ^ 2`, where
   `c_n(I_{HC}) = (rkhsToContinuousMap H hk_cont).gelfandNumber n`. -/
theorem rkhs_sampling_recovery_bound {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) :
    let S := samplingRecoveryOp H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
    let I := rkhsToContinuousMap H hk_cont
    recoveryDesignNodeCount H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n ≤ n ^ 2 + 1 ∧
      (∀ f : H, ‖f‖ ≤ 1 →
        ‖continuousToLpMap μ (I f) - S f‖ ^ 2 ≤ 3 * ∑' m : ℕ, σ (n + m) ^ 2) ∧
      (⨆ f : {f : H // ‖f‖ ≤ 1}, ‖continuousToLpMap μ (I f.1) - S f.1‖ ^ 2) ≤
        3 * ∑' m : ℕ, σ (n + m) ^ 2 ∧
      3 * ∑' m : ℕ, σ (n + m) ^ 2 ≤ 3 * (I.gelfandNumber n : ℝ) ^ 2 := by
  intro S I
  have hcount : recoveryDesignNodeCount H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n ≤ n ^ 2 + 1 :=
    recoveryDesignNodeCount_le H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n
  have hpointwise_bound : ∀ f : H, ‖f‖ ≤ 1 →
      ‖continuousToLpMap μ (I f) - S f‖ ^ 2 ≤ 3 * ∑' m : ℕ, σ (n + m) ^ 2 := fun f hf ↦ by
    let fn := mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn f
    let g := f - fn
    let d := recoveryDesign H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
    let A := recoverySystemMatrix n d.1 d.2 (recoveryDensity H μ σ ψ n) ψ
    let c := adjointSystemMulMap A
      (weightedRescaleMap d.2 (recoveryDensity H μ σ ψ n) d.1 (samplingMap d.1 (I g)))
    have hS_eq : I f - samplingRecoveryContinuous H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ
        hψ_orth hk_mercer hn f = I g - eigenSynthesisContinuous n ψ c := by
      have hlin_I : I f = I g + I fn := by
        rw [← map_add]; congr 1; simp [g]
      have hlin_S : samplingRecoveryContinuous H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ
          hψ_orth hk_mercer hn f =
          samplingRecoveryContinuous H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ
            hψ_orth hk_mercer hn g +
            samplingRecoveryContinuous H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ
              hψ_orth hk_mercer hn fn := by
        rw [← map_add]; congr 1; simp [g]
      have hfn_fix := samplingRecoveryContinuous_mercerTruncProj hk_cont μ σ hσ_nonneg hσ_anti
        hσ_sum ψ hψ_orth hk_mercer hn f
      have hSg : samplingRecoveryContinuous H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ
          hψ_orth hk_mercer hn g = eigenSynthesisContinuous n ψ c := by
        rw [samplingRecoveryContinuous_def]
        rfl
      rw [hlin_I, hlin_S, hfn_fix, hSg]
      abel
    have hLp_diff : continuousToLpMap μ (I f) - S f =
        continuousToLpMap μ (I g) - eigenSynthesisMap μ n ψ c := by
      dsimp only [S, I]
      rw [samplingRecoveryOp_def, ContinuousLinearMap.comp_apply, ← map_sub, hS_eq, map_sub,
        eigenSynthesisMap_def, ContinuousLinearMap.comp_apply]
    have horth : @inner ℂ (Lp ℂ 2 μ) _ (eigenSynthesisMap μ n ψ c) (continuousToLpMap μ (I g)) =
        0 := by
      rw [eigenSynthesisMap_def, ContinuousLinearMap.comp_apply,
        ← integral_mul_star_eq_inner_continuousToLpMap]
      have hint_eq : ∫ x, (I g) x * star (eigenSynthesisContinuous n ψ c x) ∂μ =
          ∫ x, ∑ j : Fin n, star (c j) * (g x * star (ψ j.1 x)) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [I]
        rw [rkhsToContinuousMap_apply, eigenSynthesisContinuous_apply, star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [star_mul']
        ring
      have hi_j : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          Integrable (fun x : Ω ↦ star (c j) * (g x * star (ψ j.1 x))) μ := fun j _ ↦
        (continuous_const.mul ((RKHS.continuous_of_continuous_kernel hk_cont g).mul
          (ψ j.1).continuous.star)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [hint_eq, integral_finsetSum Finset.univ hi_j]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_const_mul, integral_sub_mercerTruncProj_mul_star hk_cont μ σ hσ_nonneg hσ_anti
        hσ_sum ψ hψ_orth hk_mercer hn f j, mul_zero]
    have hpyth : ‖continuousToLpMap μ (I f) - S f‖ ^ 2 =
        ‖continuousToLpMap μ (I g)‖ ^ 2 + ‖eigenSynthesisMap μ n ψ c‖ ^ 2 := by
      rw [hLp_diff, norm_sub_sq (𝕜 := ℂ), inner_re_symm, horth, RCLike.zero_re, mul_zero,
        sub_zero]
    have hterm1 : ‖continuousToLpMap μ (I g)‖ ^ 2 ≤ σ n ^ 2 := by
      have h1 := norm_sub_mercerTruncProj_sq_le hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth
        hk_mercer hn f
      have hf2 : ‖f‖ ^ 2 ≤ 1 := sq_le_one_iff₀ (norm_nonneg f) |>.mpr hf
      exact h1.trans (mul_le_of_le_one_right (sq_nonneg _) hf2)
    have hσn_le_tail : σ n ^ 2 ≤ ∑' m : ℕ, σ (n + m) ^ 2 := by
      have htail_sum : Summable (fun m : ℕ ↦ σ (n + m) ^ 2) := by
        simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr hσ_sum
      exact htail_sum.le_tsum 0 fun _ _ ↦ sq_nonneg _
    have hA := conjTranspose_mul_recoverySystemMatrix_eq_one hk_cont μ σ hσ_nonneg hσ_anti
      hσ_sum ψ hψ_orth hk_mercer hn
    have hspec := recoveryDesign_spec H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
    have hterm2 : ‖eigenSynthesisMap μ n ψ c‖ ^ 2 ≤ 2 * ∑' m : ℕ, σ (n + m) ^ 2 := by
      rw [norm_eigenSynthesisMap μ n ψ hψ_orth c]
      have hA_norm : ‖c‖ ^ 2 ≤
          ‖weightedRescaleMap d.2 (recoveryDensity H μ σ ψ n) d.1 (samplingMap d.1 (I g))‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_adjointSystemMulMap_le hA _) 2
      have hvec_sq :
          ‖weightedRescaleMap d.2 (recoveryDensity H μ σ ψ n) d.1
              (samplingMap d.1 (I g))‖ ^ 2 =
            ∑ i, (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) * ‖g (d.1 i)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [d, I]
        simp only [weightedRescaleMap_apply, samplingMap_apply, rkhsToContinuousMap_apply,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
        have hω_pos : 0 < recoveryDensity H μ σ ψ n (d.1 i) :=
          recoveryDensity_pos hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n (d.1 i)
        rw [Real.sq_sqrt (div_nonneg (hspec.1 i) hω_pos.le)]
      have hS_pos : 0 < ∑' m : ℕ, σ (n + m) ^ 2 := by
        have hσn_pos := pos_sigma_of_lt_rank H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth
          hk_mercer hn
        exact lt_of_lt_of_le (sq_pos_of_pos hσn_pos) hσn_le_tail
      have hi_bound : ∀ i,
          (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) * ‖g (d.1 i)‖ ^ 2 ≤
            d.2 i * (2 * ∑' m : ℕ, σ (n + m) ^ 2) := fun i ↦ by
        have hω_pos : 0 < recoveryDensity H μ σ ψ n (d.1 i) :=
          recoveryDensity_pos hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n (d.1 i)
        have hpt := pointwise_sub_mercerTruncProj_sq_le hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ
          hψ_orth hk_mercer hn f (d.1 i)
        have hf2 : ‖f‖ ^ 2 ≤ 1 := sq_le_one_iff₀ (norm_nonneg f) |>.mpr hf
        have hg_le : ‖g (d.1 i)‖ ^ 2 ≤ ∑' m : ℕ, σ (n + m) ^ 2 * ‖ψ (n + m) (d.1 i)‖ ^ 2 :=
          hpt.trans (mul_le_of_le_one_left (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
            (sq_nonneg _)) hf2)
        have hω_eq := recoveryDensity_eq_tail_series hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n
          (d.1 i)
        have hdiv_le : (∑' m : ℕ, σ (n + m) ^ 2 * ‖ψ (n + m) (d.1 i)‖ ^ 2) /
            (2 * ∑' m : ℕ, σ (n + m) ^ 2) ≤ recoveryDensity H μ σ ψ n (d.1 i) := by
          rw [hω_eq]
          linarith
        have hnum_le : ∑' m : ℕ, σ (n + m) ^ 2 * ‖ψ (n + m) (d.1 i)‖ ^ 2 ≤
            recoveryDensity H μ σ ψ n (d.1 i) * (2 * ∑' m : ℕ, σ (n + m) ^ 2) :=
          (div_le_iff₀ (by positivity)).mp hdiv_le
        have hquot_le : ‖g (d.1 i)‖ ^ 2 / recoveryDensity H μ σ ψ n (d.1 i) ≤
            2 * ∑' m : ℕ, σ (n + m) ^ 2 :=
          (div_le_iff₀ hω_pos).mpr (hg_le.trans (hnum_le.trans_eq (mul_comm _ _)))
        calc
          (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) * ‖g (d.1 i)‖ ^ 2
              = d.2 i * (‖g (d.1 i)‖ ^ 2 / recoveryDensity H μ σ ψ n (d.1 i)) := by ring
          _ ≤ d.2 i * (2 * ∑' m : ℕ, σ (n + m) ^ 2) :=
              mul_le_mul_of_nonneg_left hquot_le (hspec.1 i)
      have hsum_bound :
          ∑ i, (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) * ‖g (d.1 i)‖ ^ 2 ≤
            2 * ∑' m : ℕ, σ (n + m) ^ 2 := by
        calc
          ∑ i, (d.2 i / recoveryDensity H μ σ ψ n (d.1 i)) * ‖g (d.1 i)‖ ^ 2
              ≤ ∑ i, d.2 i * (2 * ∑' m : ℕ, σ (n + m) ^ 2) :=
                Finset.sum_le_sum fun i _ ↦ hi_bound i
          _ = (∑ i, d.2 i) * (2 * ∑' m : ℕ, σ (n + m) ^ 2) := (Finset.sum_mul _ _ _).symm
          _ = 2 * ∑' m : ℕ, σ (n + m) ^ 2 := by rw [hspec.2.1, one_mul]
      exact hA_norm.trans (hvec_sq ▸ hsum_bound)
    linarith [hpyth, hterm1, hσn_le_tail, hterm2]
  refine ⟨hcount, hpointwise_bound, ?_, ?_⟩
  · have : Nonempty {f : H // ‖f‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
    exact ciSup_le fun f ↦ hpointwise_bound f.1 f.2
  · have hg := tail_sum_sigma_sq_le_gelfandNumber_sq hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth
      hk_mercer n
    linarith

section MercerWitness

private lemma kernel_sum_norm_le (j : ℕ) (x y : UnitAddCircle) :
    ‖(((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) * fourier (Equiv.intEquivNat.symm j) x *
        star (fourier (Equiv.intEquivNat.symm j) y)‖ ≤ (1 / 4 : ℝ) ^ j := by
  have hf1 : ‖fourier (T := (1 : ℝ)) (Equiv.intEquivNat.symm j) x‖ = 1 := by
    rw [fourier_apply]; exact Circle.norm_coe _
  have hf2 : ‖fourier (T := (1 : ℝ)) (Equiv.intEquivNat.symm j) y‖ = 1 := by
    rw [fourier_apply]; exact Circle.norm_coe _
  rw [norm_mul, norm_mul, norm_star, hf1, hf2, mul_one, mul_one, norm_pow, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm j 2, pow_mul]
  norm_num

private lemma summable_unitCircleKernel (x y : UnitAddCircle) :
    Summable (fun j : ℕ ↦
      (((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) * fourier (Equiv.intEquivNat.symm j) x *
        star (fourier (Equiv.intEquivNat.symm j) y)) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun j ↦ kernel_sum_norm_le j x y)

private lemma star_tsum_unitCircleKernel (x y : UnitAddCircle) :
    star (∑' j : ℕ, (((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) *
        fourier (Equiv.intEquivNat.symm j) x * star (fourier (Equiv.intEquivNat.symm j) y)) =
      ∑' j : ℕ, (((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) *
        fourier (Equiv.intEquivNat.symm j) y * star (fourier (Equiv.intEquivNat.symm j) x) := by
  have hhas := (summable_unitCircleKernel x y).hasSum.star
  rw [← hhas.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hstar_real : star (((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) = (((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) := by
    rw [Complex.star_def, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.conj_ofReal]
  rw [star_mul', star_mul', star_star, hstar_real]
  ring

private noncomputable def unitCircleMercerKernel :
    Matrix UnitAddCircle UnitAddCircle (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun x y ↦
    (∑' j : ℕ, (((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) * fourier (Equiv.intEquivNat.symm j) x *
      star (fourier (Equiv.intEquivNat.symm j) y)) • (1 : ℂ →L[ℂ] ℂ)

private lemma posSemidef_unitCircleMercerKernel : unitCircleMercerKernel.PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun u ↦ ?_
    refine ext_inner_right ℂ fun v ↦ ?_
    rw [Matrix.conjTranspose_apply]
    change ⟪ContinuousLinearMap.adjoint (unitCircleMercerKernel y x) u, v⟫_ℂ =
      ⟪unitCircleMercerKernel x y u, v⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [unitCircleMercerKernel, Matrix.of_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
      RCLike.inner_apply, ← Complex.star_def, star_mul']
    rw [star_tsum_unitCircleKernel x y]
    ring
  · have hterm_eq : ∀ x x' : UnitAddCircle,
        ⟪unitCircleMercerKernel x' x (vv x), vv x'⟫_ℂ =
          ∑' j : ℕ, (((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) *
            (star (vv x) * fourier (Equiv.intEquivNat.symm j) x) *
            (vv x' * star (fourier (Equiv.intEquivNat.symm j) x')) := fun x x' ↦ by
      simp only [unitCircleMercerKernel, Matrix.of_apply, smul_apply, one_apply_eq_self,
        smul_eq_mul, RCLike.inner_apply, ← Complex.star_def, star_mul']
      rw [star_tsum_unitCircleKernel x' x, ← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      ring
    have hsum_pair : ∀ (x x' : UnitAddCircle), Summable (fun j : ℕ ↦
        (((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) * (star (vv x) * fourier (Equiv.intEquivNat.symm j) x) *
          (vv x' * star (fourier (Equiv.intEquivNat.symm j) x'))) := fun x x' ↦ by
      have heq : (fun j : ℕ ↦ (((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) *
          (star (vv x) * fourier (Equiv.intEquivNat.symm j) x) *
          (vv x' * star (fourier (Equiv.intEquivNat.symm j) x'))) =
          fun j ↦ (star (vv x) * vv x') * ((((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) *
            fourier (Equiv.intEquivNat.symm j) x *
            star (fourier (Equiv.intEquivNat.symm j) x')) := by
        funext j; ring
      rw [heq]
      exact (summable_unitCircleKernel x x').mul_left _
    have hsum_outer : ∀ x ∈ vv.support, Summable (fun j : ℕ ↦
        ∑ x' ∈ vv.support, (((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) *
          (star (vv x) * fourier (Equiv.intEquivNat.symm j) x) *
          (vv x' * star (fourier (Equiv.intEquivNat.symm j) x'))) := fun x _ ↦
      summable_sum fun x' _ ↦ hsum_pair x x'
    have hquad_eq : (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪unitCircleMercerKernel x' x w, w'⟫_ℂ) =
        ∑' j : ℕ, ((((1 / 2 : ℝ) ^ j) ^ 2 *
          ‖∑ x ∈ vv.support, star (vv x) * fourier (Equiv.intEquivNat.symm j) x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Finsupp.sum]
      have h1 : ∀ x ∈ vv.support,
          ∑ x' ∈ vv.support, ⟪unitCircleMercerKernel x' x (vv x), vv x'⟫_ℂ =
            ∑' j : ℕ, ∑ x' ∈ vv.support, (((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) *
              (star (vv x) * fourier (Equiv.intEquivNat.symm j) x) *
              (vv x' * star (fourier (Equiv.intEquivNat.symm j) x')) := fun x _ ↦ by
        simp_rw [hterm_eq x]
        exact (Summable.tsum_finsetSum fun x' _ ↦ hsum_pair x x').symm
      rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum hsum_outer]
      refine tsum_congr fun j ↦ ?_
      have hfac : ∑ x ∈ vv.support, ∑ x' ∈ vv.support, (((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) *
          (star (vv x) * fourier (Equiv.intEquivNat.symm j) x) *
          (vv x' * star (fourier (Equiv.intEquivNat.symm j) x')) =
          (((1 / 2 : ℝ) ^ j) ^ 2 : ℂ) *
            ((∑ x ∈ vv.support, star (vv x) * fourier (Equiv.intEquivNat.symm j) x) *
            star (∑ x' ∈ vv.support, star (vv x') * fourier (Equiv.intEquivNat.symm j) x')) := by
        rw [star_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [star_mul', star_star]
        ring
      rw [hfac, Complex.star_def, Complex.mul_conj']
      norm_cast
    have hreal_sum : Summable (fun j : ℕ ↦ ((1 / 2 : ℝ) ^ j) ^ 2 *
        ‖∑ x ∈ vv.support, star (vv x) * fourier (Equiv.intEquivNat.symm j) x‖ ^ 2) := by
      let B := (∑ x ∈ vv.support, ‖vv x‖) ^ 2
      have hgeom_eq : (fun j : ℕ ↦ (1 / 4 : ℝ) ^ j * B) = fun j : ℕ ↦ ((1 / 2 : ℝ) ^ j) ^ 2 * B :=
        funext fun j ↦ by
          have hpow : (1 / 4 : ℝ) ^ j = ((1 / 2 : ℝ) ^ j) ^ 2 := by
            rw [← pow_mul, mul_comm j 2, pow_mul]
            norm_num
          rw [hpow]
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun j ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        (hgeom_eq ▸ (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right B)
      have htri : ‖∑ x ∈ vv.support, star (vv x) * fourier (Equiv.intEquivNat.symm j) x‖ ≤
          ∑ x ∈ vv.support, ‖vv x‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
        have hf1 : ‖fourier (T := (1 : ℝ)) (Equiv.intEquivNat.symm j) x‖ = 1 := by
          rw [fourier_apply]; exact Circle.norm_coe _
        rw [norm_mul, norm_star, hf1, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [hquad_eq, ← Complex.ofReal_tsum, RCLike.re_to_complex, Complex.ofReal_re]
    exact tsum_nonneg fun j ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Concrete non-degenerate infinite-dimensional Mercer RKHS recovery witness on
`UnitAddCircle` with normalized Haar probability measure `AddCircle.haarAddCircle`, Fourier
eigenfunctions `fourier (Equiv.intEquivNat.symm j)`, and singular values `σ j = (1 / 2) ^ j`. -/
theorem exists_mercer_rkhs_recovery_witness (n : ℕ) :
    ∃ (Ω : Type) (_ : TopologicalSpace Ω) (_ : CompactSpace Ω)
      (_ : MeasurableSpace Ω) (_ : BorelSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : RKHS ℂ H Ω ℂ)
      (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
      (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
      (hσ_sum : Summable fun j ↦ σ j ^ 2) (ψ : ℕ → C(Ω, ℂ))
      (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
      (hk_mercer : ∀ x y : Ω,
        HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1)),
      ∃ hn : (n : Cardinal) < Module.rank ℂ H,
        0 < ∑' m : ℕ, σ (n + m) ^ 2 ∧
        recoveryDesignNodeCount H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n ≤ n ^ 2 + 1 ∧
        (⨆ f : {f : H // ‖f‖ ≤ 1},
          ‖continuousToLpMap μ (rkhsToContinuousMap H hk_cont f.1) -
            samplingRecoveryOp H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
              f.1‖ ^ 2) ≤ 3 * ∑' m : ℕ, σ (n + m) ^ 2 ∧
        3 * ∑' m : ℕ, σ (n + m) ^ 2 ≤
          3 * ((rkhsToContinuousMap H hk_cont).gelfandNumber n : ℝ) ^ 2 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  have : Fact unitCircleMercerKernel.PosSemidef := ⟨posSemidef_unitCircleMercerKernel⟩
  let H := RKHS.OfKernel unitCircleMercerKernel
  let σ : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ j
  have hσ_nonneg : ∀ j, 0 ≤ σ j := fun j ↦ by positivity
  have hσ_anti : Antitone σ := fun a b hab ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  have hσ_sum : Summable fun j ↦ σ j ^ 2 := by
    have heq : (fun j : ℕ ↦ σ j ^ 2) = fun j ↦ (1 / 4 : ℝ) ^ j := by
      funext j
      change ((1 / 2 : ℝ) ^ j) ^ 2 = (1 / 4 : ℝ) ^ j
      rw [← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    rw [heq]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let ψ : ℕ → C(UnitAddCircle, ℂ) := fun j ↦ fourier (Equiv.intEquivNat.symm j)
  have hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0 := fun j l ↦ by
    have horth := orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ)))
      (Equiv.intEquivNat.symm l) (Equiv.intEquivNat.symm j)
    have hin : @inner ℂ (Lp ℂ 2 μ) _ (fourierLp 2 (Equiv.intEquivNat.symm l))
        (fourierLp 2 (Equiv.intEquivNat.symm j)) = ∫ y, ψ j y * star (ψ l y) ∂μ := by
      rw [ContinuousMap.inner_toLp μ (fourier (Equiv.intEquivNat.symm l))
        (fourier (Equiv.intEquivNat.symm j))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [← Complex.star_def]
    rw [hin] at horth
    rw [horth]
    by_cases hjl : j = l
    · subst hjl; simp
    · have hne : Equiv.intEquivNat.symm l ≠ Equiv.intEquivNat.symm j :=
        fun h ↦ hjl (Equiv.intEquivNat.symm.injective h).symm
      simp [hjl, hne]
  have hk_mercer : ∀ x y : UnitAddCircle,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1) :=
    fun x y ↦ by
    have hker_eq : RKHS.kernel H x y = unitCircleMercerKernel x y := by
      simpa only [H] using congrFun (congrFun RKHS.OfKernel.kernel_ofKernel x) y
    rw [hker_eq]
    dsimp only [σ, ψ]
    simp only [Complex.ofReal_pow]
    simpa only [unitCircleMercerKernel, Matrix.of_apply, smul_apply, one_apply_eq_self,
      smul_eq_mul, mul_one] using (summable_unitCircleKernel x y).hasSum
  have hk_cont : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦ RKHS.kernel H p.1 p.2) := by
    have hker_fun : (fun p : UnitAddCircle × UnitAddCircle ↦ RKHS.kernel H p.1 p.2) =
        fun p ↦ (∑' j : ℕ, (σ j ^ 2 : ℂ) * ψ j p.1 * star (ψ j p.2)) • (1 : ℂ →L[ℂ] ℂ) := by
      funext p
      have hker_eq : RKHS.kernel H p.1 p.2 = unitCircleMercerKernel p.1 p.2 := by
        simpa only [H] using congrFun (congrFun RKHS.OfKernel.kernel_ofKernel p.1) p.2
      rw [hker_eq]
      dsimp only [unitCircleMercerKernel, σ, ψ]
      rw [Matrix.of_apply]
      simp only [Complex.ofReal_pow]
    rw [hker_fun]
    refine Continuous.smul (f := fun p : UnitAddCircle × UnitAddCircle ↦
        ∑' j : ℕ, (σ j ^ 2 : ℂ) * ψ j p.1 * star (ψ j p.2))
      (g := fun _ : UnitAddCircle × UnitAddCircle ↦ (1 : ℂ →L[ℂ] ℂ)) ?_ continuous_const
    refine continuous_tsum (u := fun j : ℕ ↦ (1 / 4 : ℝ) ^ j) ?_
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    · intro j
      exact (continuous_const.mul ((ψ j).continuous.comp continuous_fst)).mul
        ((ψ j).continuous.comp continuous_snd).star
    · intro j p
      simpa only [σ, ψ, Complex.ofReal_pow] using kernel_sum_norm_le j p.1 p.2
  have hn_rank : (n : Cardinal) < Module.rank ℂ H := by
    let b := mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
    have hpos_j : ∀ j : ℕ, 0 < σ j := fun j ↦ by positivity
    let v : Fin (n + 1) → H := fun j ↦ b ⟨j.1, hpos_j j.1⟩
    have hv_lin : LinearIndependent ℂ v :=
      (b.orthonormal.comp (fun j : Fin (n + 1) ↦ ⟨j.1, hpos_j j.1⟩)
        (fun a b hab ↦ Fin.ext (congrArg Subtype.val hab))).linearIndependent
    have hle : ((n + 1 : ℕ) : Cardinal) ≤ Module.rank ℂ H := by
      simpa only [Cardinal.mk_fin] using hv_lin.cardinal_le_rank
    have hlt : (n : Cardinal) < ((n + 1 : ℕ) : Cardinal) := by
      exact_mod_cast Nat.lt_succ_self n
    exact hlt.trans_le hle
  have htail_pos : 0 < ∑' m : ℕ, σ (n + m) ^ 2 := by
    have htail_sum : Summable (fun m : ℕ ↦ σ (n + m) ^ 2) := by
      simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr hσ_sum
    have h0_pos : 0 < σ (n + 0) ^ 2 := sq_pos_of_pos (by positivity)
    exact lt_of_lt_of_le h0_pos (htail_sum.le_tsum 0 fun _ _ ↦ sq_nonneg _)
  have hbound := rkhs_sampling_recovery_bound hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth
    hk_mercer hn_rank
  exact ⟨UnitAddCircle, inferInstance, inferInstance, inferInstance, inferInstance, μ,
    inferInstance, H, inferInstance, inferInstance, inferInstance, inferInstance, hk_cont, σ,
    hσ_nonneg, hσ_anti, hσ_sum, ψ, hψ_orth, hk_mercer, hn_rank, htail_pos, hbound.1,
    hbound.2.2.1, hbound.2.2.2⟩

end MercerWitness

end Papers.arxiv_2412_02489
