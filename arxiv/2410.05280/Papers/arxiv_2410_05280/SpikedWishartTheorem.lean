module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Brooks, "Sampling Spiked Wishart
   Eigenvalues", arXiv:2410.05280 (v1), https://arxiv.org/abs/2410.05280v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05280.Bidiagonalization
public import TauCeti.Probability.Distributions.Wishart.Basic

/-!
# Theorem 3.1: Sampling Eigenvalues of the $k$-Spiked Wishart Distribution

This module formalizes Theorem 3.1 (`\label{thm-sample}`, lines 276–302 & 375–388) of
Thomas G. Brooks, *Sampling Spiked Wishart Eigenvalues*, `arXiv:2410.05280v1`, together with its
connections to the Gaussian-Gram Wishart family, the pseudo-Wishart regime ($n < m$), the
$(k+1)$-diagonal band sparsity of $\mathbf{H}$, and concrete multi-spike non-vacuity witnesses:

1. **Spiked Gaussian and $(k+1)$-diagonal banded ensembles**:
   * `IsSpikedGaussianMatrix k σ G P`: the $m \times n$ random matrix $\mathbf{G}$ has independent
     entries $(\mathbf{G})_{i,j} \sim N(0, \sigma_i^2)$ with $\sigma_i > 0$ and $\sigma_i = 1$ for
     all $i > k$ (0-indexed `k ≤ r.val`, lines 278–281).
   * `IsSpikedBandedMatrix k σ H P'`: the $m \times n$ random matrix $\mathbf{H}$ has independent
     entries satisfying Conditions 1–4 of Theorem 3.1 (lines 282–297).
   * `isSpikedBandedMatrix_reductionSeq_last`: after $n$ two-sided Householder steps,
     $\mathbf{G}_n(\omega) = \mathrm{reductionSeq}\ k\ (\mathbf{G}\ \omega)\ n$ satisfies
     `IsSpikedBandedMatrix k σ` (line 375).
2. **Main Theorem 3.1**:
   * `map_wishartEigenvalues_eq_of_isSpikedBandedMatrix` and
     `identDistrib_wishartEigenvalues_of_isSpikedBandedMatrix`: the eigenvalues of
     $\mathbf{W} = \mathbf{G}\mathbf{G}^T$ and the eigenvalues of
     $\mathbf{W}' = \mathbf{H}\mathbf{H}^T$ have the same distribution (lines 299–300, 375–381).
   * `map_singularValues_eq_of_isSpikedBandedMatrix` and
     `identDistrib_singularValues_of_isSpikedBandedMatrix`: the singular values of $\mathbf{G}$ and
     $\mathbf{H}$ have the same distribution (lines 377–381).
3. **Wishart Gram representation, pseudo-Wishart rank bound, and $(k+1)$-diagonal sparsity**:
   * `coe_wishartGram_cols_eq_wishartMatrix`, `rank_wishartMatrix_le`, and
     `det_wishartMatrix_eq_zero_of_lt`: link between `wishartMatrix G = G * Gᵀ` and
     `TauCeti.Probability.wishartGram`, and low-rank singularity in the pseudo-Wishart regime
     $n < m$ (lines 195, 209–233, 519–531).
   * `ae_eq_zero_outside_band_of_isSpikedBandedMatrix` and
     `ae_support_bounds_of_isSpikedBandedMatrix`: $(k+1)$-diagonal band sparsity and active
     top-left $\min(m, n + k) \times \min(m, n)$ submatrix support of $\mathbf{H}$ (lines 383–388,
     417–419).
4. **Non-vacuity witnesses**:
   * `isSpikedGaussianMatrix_canonical`, `isSpikedBandedMatrix_canonical`, and concrete 3-spike
     example `threeSpikeStdDev` with $(\sigma_0, \sigma_1, \sigma_2) = (100, 30, 10)$ and bulk
     $\sigma_r = 1$ (Figures 1–2, lines 406–407 & 437–438).

## Main declarations

* `Papers.arxiv_2410_05280.IsSpikedGaussianMatrix`,
  `Papers.arxiv_2410_05280.IsSpikedBandedMatrix`: the hypothesis predicates of Theorem 3.1.
* `Papers.arxiv_2410_05280.isSpikedBandedMatrix_reductionSeq_last`: $\mathbf{G}_n$ satisfies the
  $(k+1)$-diagonal banded distribution of Theorem 3.1.
* `Papers.arxiv_2410_05280.map_wishartEigenvalues_eq_of_isSpikedBandedMatrix`,
  `Papers.arxiv_2410_05280.identDistrib_wishartEigenvalues_of_isSpikedBandedMatrix`: Theorem 3.1.
* `Papers.arxiv_2410_05280.map_singularValues_eq_of_isSpikedBandedMatrix`,
  `Papers.arxiv_2410_05280.identDistrib_singularValues_of_isSpikedBandedMatrix`: singular-value
  version of Theorem 3.1.
* `Papers.arxiv_2410_05280.coe_wishartGram_cols_eq_wishartMatrix`,
  `Papers.arxiv_2410_05280.rank_wishartMatrix_le`,
  `Papers.arxiv_2410_05280.det_wishartMatrix_eq_zero_of_lt`: Wishart Gram identity and
  pseudo-Wishart rank bound.
* `Papers.arxiv_2410_05280.ae_eq_zero_outside_band_of_isSpikedBandedMatrix`,
  `Papers.arxiv_2410_05280.ae_support_bounds_of_isSpikedBandedMatrix`: $(k+1)$-diagonal band
  sparsity and active submatrix bounds.

## Source correspondence

* `sampling_spiked_wishart_eigenvalues.tex` (`arXiv:2410.05280v1`):
  * Section `Introduction` (`\label{introduction}`, lines 209–234) and Section `Discussion`
    (`\label{discussion}`, lines 519–536): `coe_wishartGram_cols_eq_wishartMatrix`,
    `rank_wishartMatrix_le`, `det_wishartMatrix_eq_zero_of_lt`.
  * Theorem 3.1 (`\label{thm-sample}`, lines 276–302 & 375–381):
    `IsSpikedGaussianMatrix`, `IsSpikedBandedMatrix`, `isSpikedBandedMatrix_reductionSeq_last`,
    `map_wishartEigenvalues_eq_of_isSpikedBandedMatrix`,
    `identDistrib_wishartEigenvalues_of_isSpikedBandedMatrix`,
    `map_singularValues_eq_of_isSpikedBandedMatrix`,
    `identDistrib_singularValues_of_isSpikedBandedMatrix`.
  * Band sparsity and active submatrix support (lines 383–388 & 417–419):
    `ae_eq_zero_outside_band_of_isSpikedBandedMatrix`,
    `ae_support_bounds_of_isSpikedBandedMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2410_05280

/-! ### 1. Spiked Gaussian and $(k+1)$-diagonal banded matrix ensembles (Theorem 3.1) -/

section Ensembles

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {m n : ℕ}

/-- Hypothesis predicate for the $m \times n$ spiked Gaussian matrix $\mathbf{G}$ in Theorem 3.1
(`\label{thm-sample}`, lines 278–281):
* `1 ≤ k` ($k \ge 1$ spiked components),
* `∀ r, 0 < σ r` (positive standard deviations $\sigma_i > 0$),
* `∀ r : Fin m, k ≤ r.val → σ r = 1` ($\sigma_i = 1$ for all 1-indexed $i > k$, i.e. 0-indexed
  `r.val ≥ k`),
* all entries of $\mathbf{G}$ are mutually independent, and
* $(\mathbf{G})_{r,c} \sim N(0, \sigma_r^2)$ for all $r, c$. -/
structure IsSpikedGaussianMatrix (k : ℕ) (σ : Fin m → ℝ)
    (G : Ω → Matrix (Fin m) (Fin n) ℝ) (P : Measure Ω) : Prop where
  one_le_k : 1 ≤ k
  sigma_pos : ∀ r : Fin m, 0 < σ r
  sigma_eq_one_of_ge : ∀ r : Fin m, k ≤ r.val → σ r = 1
  indep_entries : iIndepFun (fun (idx : Fin m × Fin n) ω ↦ G ω idx.1 idx.2) P
  hasLaw_entry : ∀ (r : Fin m) (c : Fin n),
    HasLaw (fun ω ↦ G ω r c) (gaussianReal 0 (gaussianVar (σ r))) P

/-- `IsSpikedGaussianMatrix k σ G P` is equivalent to `1 ≤ k`, `σ > 0`, `σ_r = 1` for `r ≥ k`, and
`HasLaw G (matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))) P`. -/
theorem isSpikedGaussianMatrix_iff_hasLaw_matrixPiMeasure {k : ℕ} {σ : Fin m → ℝ}
    {G : Ω → Matrix (Fin m) (Fin n) ℝ} {P : Measure Ω} :
    IsSpikedGaussianMatrix k σ G P ↔
      1 ≤ k ∧ (∀ r : Fin m, 0 < σ r) ∧ (∀ r : Fin m, k ≤ r.val → σ r = 1) ∧
        HasLaw G (matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))) P := by
  rw [hasLaw_matrixPiMeasure_iff (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))]
  constructor
  · rintro ⟨hk, hσ, hspike, hindep, hlaw⟩
    exact ⟨hk, hσ, hspike, hindep, hlaw⟩
  · rintro ⟨hk, hσ, hspike, hindep, hlaw⟩
    exact ⟨hk, hσ, hspike, hindep, hlaw⟩

/-- Hypothesis predicate for the $m \times n$ $(k+1)$-diagonal banded random matrix $\mathbf{H}$ in
Theorem 3.1 (`\label{thm-sample}`, lines 282–297, 0-indexed):
* all entries of $\mathbf{H}$ are mutually independent (line 282),
* **Condition 1 (line 289)**: $(\mathbf{H})_{i,i} \sim \sigma_i \chi_{n - i + 1}$
  (`r.val = c.val`),
* **Condition 2 (lines 291–292)**: $(\mathbf{H})_{i, i - k} \sim \sigma_i \chi_{m - i + 1}$ for
  $i > k$ (`r.val = c.val + k`),
* **Condition 3 (line 294)**: $(\mathbf{H})_{i,j} \sim N(0, \sigma_i^2)$ for $i - k < j < i$
  (`c.val < r.val ∧ r.val < c.val + k`), and
* **Condition 4 (line 296)**: $(\mathbf{H})_{i,j} = 0$ (distributed as `Measure.dirac 0`) for
  $j > i$ or $j < i - k$ (`r.val < c.val ∨ c.val + k < r.val`). -/
structure IsSpikedBandedMatrix (k : ℕ) (σ : Fin m → ℝ)
    (H : Ω' → Matrix (Fin m) (Fin n) ℝ) (P' : Measure Ω') : Prop where
  indep_entries : iIndepFun (fun (idx : Fin m × Fin n) ω ↦ H ω idx.1 idx.2) P'
  hasLaw_diag : ∀ (r : Fin m) (c : Fin n), r.val = c.val →
    HasLaw (fun ω ↦ H ω r c) (chiMeasure ((n - c.val : ℕ) : ℝ) (σ r)) P'
  hasLaw_kSubdiag : ∀ (r : Fin m) (c : Fin n), r.val = c.val + k →
    HasLaw (fun ω ↦ H ω r c) (chiMeasure ((m - r.val : ℕ) : ℝ) (σ r)) P'
  hasLaw_subdiag_gaussian : ∀ (r : Fin m) (c : Fin n), c.val < r.val → r.val < c.val + k →
    HasLaw (fun ω ↦ H ω r c) (gaussianReal 0 (gaussianVar (σ r))) P'
  hasLaw_outside_band : ∀ (r : Fin m) (c : Fin n), r.val < c.val ∨ c.val + k < r.val →
    HasLaw (fun ω ↦ H ω r c) (Measure.dirac 0) P'

/-- When `1 ≤ k` and `∀ r, 0 < σ r`, `IsSpikedBandedMatrix k σ H P'` holds if and only if `H` has
joint law `matrixPiMeasure (spikedBandedEntryMeasure m n k σ)`. -/
theorem isSpikedBandedMatrix_iff_hasLaw_matrixPiMeasure {k : ℕ} (hk : 1 ≤ k)
    {σ : Fin m → ℝ} (hσ : ∀ r : Fin m, 0 < σ r)
    {H : Ω' → Matrix (Fin m) (Fin n) ℝ} {P' : Measure Ω'} :
    IsSpikedBandedMatrix k σ H P' ↔
      HasLaw H (matrixPiMeasure (spikedBandedEntryMeasure m n k σ)) P' := by
  let _ : ∀ r c, IsProbabilityMeasure (spikedBandedEntryMeasure m n k σ r c) :=
    isProbabilityMeasure_spikedBandedEntryMeasure hσ
  rw [hasLaw_matrixPiMeasure_iff (spikedBandedEntryMeasure m n k σ)]
  constructor
  · intro hH
    refine ⟨hH.indep_entries, fun r c ↦ ?_⟩
    rw [spikedBandedEntryMeasure_def]
    by_cases h1 : r.val = c.val
    · rw [ite_eq_left h1]
      exact hH.hasLaw_diag r c h1
    · rw [ite_eq_right h1]
      by_cases h2 : c.val < r.val ∧ r.val < c.val + k
      · rw [ite_eq_left h2]
        exact hH.hasLaw_subdiag_gaussian r c h2.1 h2.2
      · rw [ite_eq_right h2]
        by_cases h3 : r.val = c.val + k
        · rw [ite_eq_left h3]
          exact hH.hasLaw_kSubdiag r c h3
        · rw [ite_eq_right h3]
          exact hH.hasLaw_outside_band r c (by omega)
  · rintro ⟨hindep, hcoord⟩
    refine ⟨hindep, ?_, ?_, ?_, ?_⟩
    · intro r c hrc
      have h := hcoord r c
      rwa [spikedBandedEntryMeasure_def, ite_eq_left hrc] at h
    · intro r c hrc
      have h := hcoord r c
      have h1 : r.val ≠ c.val := by omega
      have h2 : ¬ (c.val < r.val ∧ r.val < c.val + k) := by omega
      rwa [spikedBandedEntryMeasure_def, ite_eq_right h1, ite_eq_right h2, ite_eq_left hrc] at h
    · intro r c h1 h2
      have h := hcoord r c
      have hne : r.val ≠ c.val := by omega
      rwa [spikedBandedEntryMeasure_def, ite_eq_right hne, ite_eq_left ⟨h1, h2⟩] at h
    · intro r c hout
      have h := hcoord r c
      rcases hout with hlt | hgt
      · rwa [spikedBandedEntryMeasure_of_lt hk σ hlt] at h
      · rwa [spikedBandedEntryMeasure_of_add_lt σ hgt] at h

/-- **Terminal step of the inductive reduction (line 375)**:
If $\mathbf{G}$ satisfies `IsSpikedGaussianMatrix k σ G P`, then $\mathbf{H} := \mathbf{G}_n$
(`fun ω ↦ reductionSeq k (G ω) n`) satisfies `IsSpikedBandedMatrix k σ` under `P`. -/
theorem isSpikedBandedMatrix_reductionSeq_last {k : ℕ} {σ : Fin m → ℝ}
    {G : Ω → Matrix (Fin m) (Fin n) ℝ} {P : Measure Ω}
    (hG : IsSpikedGaussianMatrix k σ G P) :
    IsSpikedBandedMatrix k σ (fun ω ↦ reductionSeq k (G ω) n) P := by
  rw [isSpikedBandedMatrix_iff_hasLaw_matrixPiMeasure hG.one_le_k hG.sigma_pos]
  have hGlaw := (isSpikedGaussianMatrix_iff_hasLaw_matrixPiMeasure.mp hG).2.2.2
  have hGn := hasLaw_reductionSeq hG.one_le_k hG.sigma_pos hG.sigma_eq_one_of_ge hGlaw n
  have hlast : stepEntryMeasure m n k n σ = spikedBandedEntryMeasure m n k σ :=
    funext fun r ↦ funext fun c ↦ stepEntryMeasure_last m n k σ r c
  rwa [hlast] at hGn

/-! ### 2. Main Theorem 3.1 (`\label{thm-sample}`, lines 276–302 & 375–381) -/

/-- **Theorem 3.1 (`\label{thm-sample}`, lines 276–302 & 375–381, measure-pushforward form).**
Let $\mathbf{W} := \mathbf{G}\mathbf{G}^T$ where $\mathbf{G}$ satisfies
`IsSpikedGaussianMatrix k σ G P`, and let $\mathbf{W}' := \mathbf{H}\mathbf{H}^T$ where
$\mathbf{H}$ satisfies `IsSpikedBandedMatrix k σ H P'`. Then the eigenvalues of $\mathbf{W}$ under
`P` and the eigenvalues of $\mathbf{W}'$ under `P'` have the exact same probability distribution. -/
theorem map_wishartEigenvalues_eq_of_isSpikedBandedMatrix {k : ℕ} {σ : Fin m → ℝ}
    {G : Ω → Matrix (Fin m) (Fin n) ℝ} {P : Measure Ω}
    {H : Ω' → Matrix (Fin m) (Fin n) ℝ} {P' : Measure Ω'}
    (hG : IsSpikedGaussianMatrix k σ G P)
    (hH : IsSpikedBandedMatrix k σ H P') :
    P.map (fun ω ↦ wishartEigenvalues (G ω)) =
      P'.map (fun ω ↦ wishartEigenvalues (H ω)) := by
  have hGn : IsSpikedBandedMatrix k σ (fun ω ↦ reductionSeq k (G ω) n) P :=
    isSpikedBandedMatrix_reductionSeq_last hG
  have hGn_law : HasLaw (fun ω ↦ reductionSeq k (G ω) n)
      (matrixPiMeasure (spikedBandedEntryMeasure m n k σ)) P :=
    (isSpikedBandedMatrix_iff_hasLaw_matrixPiMeasure hG.one_le_k hG.sigma_pos).mp hGn
  have hH_law : HasLaw H (matrixPiMeasure (spikedBandedEntryMeasure m n k σ)) P' :=
    (isSpikedBandedMatrix_iff_hasLaw_matrixPiMeasure hG.one_le_k hG.sigma_pos).mp hH
  have hlaw1 : HasLaw (fun ω ↦ wishartEigenvalues (reductionSeq k (G ω) n))
      ((matrixPiMeasure (spikedBandedEntryMeasure m n k σ)).map wishartEigenvalues) P :=
    (HasLaw.mk measurable_wishartEigenvalues.aemeasurable rfl).fun_comp hGn_law
  have hlaw2 : HasLaw (fun ω ↦ wishartEigenvalues (H ω))
      ((matrixPiMeasure (spikedBandedEntryMeasure m n k σ)).map wishartEigenvalues) P' :=
    (HasLaw.mk measurable_wishartEigenvalues.aemeasurable rfl).fun_comp hH_law
  have hinv : (fun ω ↦ wishartEigenvalues (G ω)) =
      fun ω ↦ wishartEigenvalues (reductionSeq k (G ω) n) := by
    funext ω
    exact (wishartEigenvalues_reductionSeq k (G ω) n).symm
  rw [hinv, hlaw1.map_eq, hlaw2.map_eq]

/-- **Theorem 3.1 (`\label{thm-sample}`, lines 276–302, `IdentDistrib` form on a common space).**
When $\mathbf{G}$ and $\mathbf{H}$ are defined on the same probability space $(\Omega, P)$ and
satisfy `IsSpikedGaussianMatrix k σ G P` and `IsSpikedBandedMatrix k σ H P`, the ordered
eigenvalues of $\mathbf{W} = \mathbf{G}\mathbf{G}^T$ and $\mathbf{W}' = \mathbf{H}\mathbf{H}^T$ are
identically distributed (`IdentDistrib`). -/
theorem identDistrib_wishartEigenvalues_of_isSpikedBandedMatrix {k : ℕ} {σ : Fin m → ℝ}
    {G H : Ω → Matrix (Fin m) (Fin n) ℝ} {P : Measure Ω}
    (hG : IsSpikedGaussianMatrix k σ G P)
    (hH : IsSpikedBandedMatrix k σ H P) :
    IdentDistrib (fun ω ↦ wishartEigenvalues (G ω))
      (fun ω ↦ wishartEigenvalues (H ω)) P P := by
  have hG_law := (isSpikedGaussianMatrix_iff_hasLaw_matrixPiMeasure.mp hG).2.2.2
  have hH_law :=
    (isSpikedBandedMatrix_iff_hasLaw_matrixPiMeasure hG.one_le_k hG.sigma_pos).mp hH
  exact
    { aemeasurable_fst := measurable_wishartEigenvalues.comp_aemeasurable hG_law.aemeasurable
      aemeasurable_snd := measurable_wishartEigenvalues.comp_aemeasurable hH_law.aemeasurable
      map_eq := map_wishartEigenvalues_eq_of_isSpikedBandedMatrix hG hH }

/-- **Singular-value equivalence of Theorem 3.1 (lines 377–381, measure-pushforward form).**
Under the hypotheses of Theorem 3.1, the ordered singular values of $\mathbf{G}$ under `P` and the
ordered singular values of $\mathbf{H}$ under `P'` have the same distribution. -/
theorem map_singularValues_eq_of_isSpikedBandedMatrix {k : ℕ} {σ : Fin m → ℝ}
    {G : Ω → Matrix (Fin m) (Fin n) ℝ} {P : Measure Ω}
    {H : Ω' → Matrix (Fin m) (Fin n) ℝ} {P' : Measure Ω'}
    (hG : IsSpikedGaussianMatrix k σ G P)
    (hH : IsSpikedBandedMatrix k σ H P') :
    P.map (fun ω (i : Fin (Fintype.card (Fin m))) ↦
        (Matrix.toEuclideanLin (G ω)).singularValues i) =
      P'.map (fun ω (i : Fin (Fintype.card (Fin m))) ↦
        (Matrix.toEuclideanLin (H ω)).singularValues i) := by
  let svVec : Matrix (Fin m) (Fin n) ℝ → Fin (Fintype.card (Fin m)) → ℝ :=
    fun M i ↦ (Matrix.toEuclideanLin M).singularValues i
  have hmeas_sv : Measurable svVec := by
    have hfn : svVec =
        (fun v : Fin (Fintype.card (Fin m)) → ℝ ↦ fun i ↦ Real.sqrt (v i)) ∘
          wishartEigenvalues := by
      funext M; ext i; exact singularValues_eq_sqrt_wishartEigenvalues M i
    rw [hfn]
    exact (measurable_pi_iff.mpr fun i ↦
      Real.continuous_sqrt.measurable.comp (measurable_pi_apply i)).comp
      measurable_wishartEigenvalues
  have hGn : IsSpikedBandedMatrix k σ (fun ω ↦ reductionSeq k (G ω) n) P :=
    isSpikedBandedMatrix_reductionSeq_last hG
  have hGn_law : HasLaw (fun ω ↦ reductionSeq k (G ω) n)
      (matrixPiMeasure (spikedBandedEntryMeasure m n k σ)) P :=
    (isSpikedBandedMatrix_iff_hasLaw_matrixPiMeasure hG.one_le_k hG.sigma_pos).mp hGn
  have hH_law : HasLaw H (matrixPiMeasure (spikedBandedEntryMeasure m n k σ)) P' :=
    (isSpikedBandedMatrix_iff_hasLaw_matrixPiMeasure hG.one_le_k hG.sigma_pos).mp hH
  have hlaw1 : HasLaw (fun ω ↦ svVec (reductionSeq k (G ω) n))
      ((matrixPiMeasure (spikedBandedEntryMeasure m n k σ)).map svVec) P :=
    (HasLaw.mk hmeas_sv.aemeasurable rfl).fun_comp hGn_law
  have hlaw2 : HasLaw (fun ω ↦ svVec (H ω))
      ((matrixPiMeasure (spikedBandedEntryMeasure m n k σ)).map svVec) P' :=
    (HasLaw.mk hmeas_sv.aemeasurable rfl).fun_comp hH_law
  have hinv : (fun ω ↦ svVec (G ω)) = fun ω ↦ svVec (reductionSeq k (G ω) n) := by
    funext ω; ext i; dsimp [svVec]; rw [singularValues_reductionSeq]
  change P.map (fun ω ↦ svVec (G ω)) = P'.map (fun ω ↦ svVec (H ω))
  rw [hinv, hlaw1.map_eq, hlaw2.map_eq]

/-- **Singular-value equivalence of Theorem 3.1 (`IdentDistrib` form on a common space).** -/
theorem identDistrib_singularValues_of_isSpikedBandedMatrix {k : ℕ} {σ : Fin m → ℝ}
    {G H : Ω → Matrix (Fin m) (Fin n) ℝ} {P : Measure Ω}
    (hG : IsSpikedGaussianMatrix k σ G P)
    (hH : IsSpikedBandedMatrix k σ H P) :
    IdentDistrib
      (fun ω (i : Fin (Fintype.card (Fin m))) ↦ (Matrix.toEuclideanLin (G ω)).singularValues i)
      (fun ω (i : Fin (Fintype.card (Fin m))) ↦ (Matrix.toEuclideanLin (H ω)).singularValues i)
      P P := by
  let svVec : Matrix (Fin m) (Fin n) ℝ → Fin (Fintype.card (Fin m)) → ℝ :=
    fun M i ↦ (Matrix.toEuclideanLin M).singularValues i
  have hmeas_sv : Measurable svVec := by
    have hfn : svVec =
        (fun v : Fin (Fintype.card (Fin m)) → ℝ ↦ fun i ↦ Real.sqrt (v i)) ∘
          wishartEigenvalues := by
      funext M; ext i; exact singularValues_eq_sqrt_wishartEigenvalues M i
    rw [hfn]
    exact (measurable_pi_iff.mpr fun i ↦
      Real.continuous_sqrt.measurable.comp (measurable_pi_apply i)).comp
      measurable_wishartEigenvalues
  have hG_law := (isSpikedGaussianMatrix_iff_hasLaw_matrixPiMeasure.mp hG).2.2.2
  have hH_law :=
    (isSpikedBandedMatrix_iff_hasLaw_matrixPiMeasure hG.one_le_k hG.sigma_pos).mp hH
  exact
    { aemeasurable_fst := hmeas_sv.comp_aemeasurable hG_law.aemeasurable
      aemeasurable_snd := hmeas_sv.comp_aemeasurable hH_law.aemeasurable
      map_eq := map_singularValues_eq_of_isSpikedBandedMatrix hG hH }

end Ensembles

/-! ### 3. Connection to `wishartGram` and the pseudo-Wishart regime ($n < m$) -/

section WishartGramAndPseudoWishart

variable {m n : ℕ}

/-- Viewing the $n$ columns of $G \in \mathrm{Matrix}(\mathrm{Fin}\ m)(\mathrm{Fin}\ n)\ \mathbb{R}$
as vectors in $\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ m)$, their `wishartGram` sum
equals `wishartMatrix G = G * Gᵀ` (lines 209–214). -/
theorem coe_wishartGram_cols_eq_wishartMatrix (G : Matrix (Fin m) (Fin n) ℝ) :
    (wishartGram (fun c : Fin n ↦ WithLp.toLp 2 (fun r : Fin m ↦ G r c)) :
      Matrix (Fin m) (Fin m) ℝ) = wishartMatrix G := by
  ext i j
  simp [coe_wishartGram, wishartMatrix_def, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply]

/-- The rank of the Wishart matrix $\mathbf{W} = \mathbf{G}\mathbf{G}^T$ is at most the number of
observations $n$ (lines 231–233, 530–531). -/
theorem rank_wishartMatrix_le (G : Matrix (Fin m) (Fin n) ℝ) :
    (wishartMatrix G).rank ≤ n := by
  rw [← coe_wishartGram_cols_eq_wishartMatrix G]
  simpa using rank_coe_wishartGram_le (fun c : Fin n ↦ WithLp.toLp 2 (fun r : Fin m ↦ G r c))

/-- In the **pseudo-Wishart regime** ($n < m$, lines 195, 231–233, 519–531), where there are fewer
observations than variables, $\mathbf{W} = \mathbf{G}\mathbf{G}^T$ has rank strictly less than $m$
and determinant $0$ (not full rank). -/
theorem det_wishartMatrix_eq_zero_of_lt (hnm : n < m) (G : Matrix (Fin m) (Fin n) ℝ) :
    (wishartMatrix G).det = 0 := by
  by_contra hdet
  have hunit : IsUnit (wishartMatrix G) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have hrank : (wishartMatrix G).rank = m := by
    rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]
  have hle := rank_wishartMatrix_le G
  omega

end WishartGramAndPseudoWishart

/-! ### 4. $(k+1)$-diagonal band sparsity and active submatrix support of $\mathbf{H}$ -/

section SparsityAndSupport

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n k : ℕ} {σ : Fin m → ℝ}
  {H : Ω → Matrix (Fin m) (Fin n) ℝ}

/-- Almost surely, every entry of $\mathbf{H}$ outside the $(k+1)$-diagonal lower band
(`r.val < c.val` or `c.val + k < r.val`) is zero (Theorem 3.1, Condition 4, line 296 & lines
385–387). -/
theorem ae_eq_zero_outside_band_of_isSpikedBandedMatrix
    (hH : IsSpikedBandedMatrix k σ H P) :
    ∀ᵐ ω ∂P, ∀ (r : Fin m) (c : Fin n),
      (r.val < c.val ∨ c.val + k < r.val) → H ω r c = 0 := by
  refine eventually_all.mpr fun r ↦ eventually_all.mpr fun c ↦
    eventually_imp_distrib_left.mpr fun hout ↦ ?_
  exact ((hH.hasLaw_outside_band r c hout).ae_iff
    (by fun_prop : Measurable fun x : ℝ ↦ x = 0)).mpr (by simp)

/-- Almost surely, every non-zero entry `H ω r c ≠ 0` of $\mathbf{H}$ lies in one of the $k + 1$
diagonals `c.val ≤ r.val ∧ r.val ≤ c.val + k` and within the top-left
$\min(m, n + k) \times \min(m, n)$ active submatrix (`r.val < min m (n + k)` and `c.val < min m n`,
lines 385–388 & 417–419). -/
theorem ae_support_bounds_of_isSpikedBandedMatrix
    (hH : IsSpikedBandedMatrix k σ H P) :
    ∀ᵐ ω ∂P, ∀ (r : Fin m) (c : Fin n), H ω r c ≠ 0 →
      (c.val ≤ r.val ∧ r.val ≤ c.val + k) ∧
        r.val < min m (n + k) ∧ c.val < min m n := by
  filter_upwards [ae_eq_zero_outside_band_of_isSpikedBandedMatrix hH] with ω hω r c hne
  have hband : c.val ≤ r.val ∧ r.val ≤ c.val + k := by
    by_contra hnot
    exact hne (hω r c (by omega))
  have hr := r.isLt
  have hc := c.isLt
  exact ⟨hband, by omega, by omega⟩

end SparsityAndSupport

/-! ### 5. Joint intended-domain non-vacuity and multi-spike witnesses (Figures 1–2) -/

section NonVacuity

/-- Canonical realization of `IsSpikedGaussianMatrix k σ` on the matrix probability space
`(Matrix (Fin m) (Fin n) ℝ, matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r))))`. -/
theorem isSpikedGaussianMatrix_canonical {m n k : ℕ} (hk : 1 ≤ k)
    {σ : Fin m → ℝ} (hσ : ∀ r : Fin m, 0 < σ r)
    (hspike : ∀ r : Fin m, k ≤ r.val → σ r = 1) :
    IsSpikedGaussianMatrix k σ (id : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
      (matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))) := by
  rw [isSpikedGaussianMatrix_iff_hasLaw_matrixPiMeasure]
  exact ⟨hk, hσ, hspike, aemeasurable_id, Measure.map_id⟩

/-- Canonical realization of `IsSpikedBandedMatrix k σ` on the matrix probability space
`(Matrix (Fin m) (Fin n) ℝ, matrixPiMeasure (spikedBandedEntryMeasure m n k σ))`. -/
theorem isSpikedBandedMatrix_canonical {m n k : ℕ} (hk : 1 ≤ k)
    {σ : Fin m → ℝ} (hσ : ∀ r : Fin m, 0 < σ r) :
    IsSpikedBandedMatrix k σ (id : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
      (matrixPiMeasure (spikedBandedEntryMeasure m n k σ)) := by
  rw [isSpikedBandedMatrix_iff_hasLaw_matrixPiMeasure hk hσ]
  exact ⟨aemeasurable_id, Measure.map_id⟩

/-- Concrete 3-spike standard-deviation profile with spiked standard deviations $(100, 30, 10)$
on the first $k = 3$ rows and unit variance $\sigma_r = 1$ on all remaining rows $r \ge 3$
(Figures 1–2, lines 406–407 & 437–438). -/
def threeSpikeStdDev (m : ℕ) (r : Fin m) : ℝ :=
  if r.val = 0 then 100
  else if r.val = 1 then 30
  else if r.val = 2 then 10
  else 1

theorem threeSpikeStdDev_pos (m : ℕ) (r : Fin m) : 0 < threeSpikeStdDev m r := by
  unfold threeSpikeStdDev
  split_ifs <;> norm_num

theorem threeSpikeStdDev_eq_one_of_ge (m : ℕ) (r : Fin m) (hr : 3 ≤ r.val) :
    threeSpikeStdDev m r = 1 := by
  unfold threeSpikeStdDev
  have h0 : r.val ≠ 0 := by omega
  have h1 : r.val ≠ 1 := by omega
  have h2 : r.val ≠ 2 := by omega
  simp [h0, h1, h2]

/-- Concrete non-vacuity witness for Theorem 3.1 in the 3-spike
pseudo-Wishart regime ($m = 5$ variables, $n = 3$ observations, $k = 3$ spikes $(100, 30, 10)$):
both `IsSpikedGaussianMatrix` and `IsSpikedBandedMatrix` are jointly satisfied and the Wishart
eigenvalue distributions of $\mathbf{W} = \mathbf{G}\mathbf{G}^T$ and
$\mathbf{W}' = \mathbf{H}\mathbf{H}^T$ coincide while every realization of $\mathbf{W}$ is singular
($\det \mathbf{W} = 0$). -/
theorem exists_threeSpike_pseudoWishart_witness :
    ∃ (G H : Matrix (Fin 5) (Fin 3) ℝ → Matrix (Fin 5) (Fin 3) ℝ)
      (PG PH : Measure (Matrix (Fin 5) (Fin 3) ℝ)),
      IsProbabilityMeasure PG ∧ IsProbabilityMeasure PH ∧
      IsSpikedGaussianMatrix 3 (threeSpikeStdDev 5) G PG ∧
      IsSpikedBandedMatrix 3 (threeSpikeStdDev 5) H PH ∧
      PG.map (fun M ↦ wishartEigenvalues (G M)) =
        PH.map (fun M ↦ wishartEigenvalues (H M)) ∧
      ∀ M : Matrix (Fin 5) (Fin 3) ℝ, (wishartMatrix (G M)).det = 0 := by
  let PG := matrixPiMeasure (m := 5) (n := 3)
    (fun r _ ↦ gaussianReal 0 (gaussianVar (threeSpikeStdDev 5 r)))
  let PH := matrixPiMeasure (spikedBandedEntryMeasure 5 3 3 (threeSpikeStdDev 5))
  let _ : ∀ r c, IsProbabilityMeasure
      (spikedBandedEntryMeasure 5 3 3 (threeSpikeStdDev 5) r c) :=
    isProbabilityMeasure_spikedBandedEntryMeasure (threeSpikeStdDev_pos 5)
  have hG : IsSpikedGaussianMatrix 3 (threeSpikeStdDev 5) id PG :=
    isSpikedGaussianMatrix_canonical (by decide) (threeSpikeStdDev_pos 5)
      (threeSpikeStdDev_eq_one_of_ge 5)
  have hH : IsSpikedBandedMatrix 3 (threeSpikeStdDev 5) id PH :=
    isSpikedBandedMatrix_canonical (by decide) (threeSpikeStdDev_pos 5)
  refine ⟨id, id, PG, PH, inferInstance, inferInstance, hG, hH,
    map_wishartEigenvalues_eq_of_isSpikedBandedMatrix hG hH,
    fun M ↦ det_wishartMatrix_eq_zero_of_lt (by decide) M⟩

end NonVacuity

end Papers.arxiv_2410_05280
