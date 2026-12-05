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

public import Papers.arxiv_2410_05280.BlockHouseholder

/-!
# Inductive Householder Reduction of Spiked Gaussian Matrices

This module formalizes the inductive $(k+1)$-diagonal reduction $\mathbf{G}_0, \mathbf{G}_1, \dots,
\mathbf{G}_n$ of Section 3 (`\label{sampling-eigenvalues-of-the-k-spiked-wishart}`, lines 319–374)
of Thomas G. Brooks, *Sampling Spiked Wishart Eigenvalues*, `arXiv:2410.05280v1`:

1. **Inductive reduction sequence $\mathbf{G}_0, \dots, \mathbf{G}_n$**:
   * `rightStepOrthogonal`, `rightStepMatrix` ($\mathbf{G}_{i-1}' = \mathbf{G}_{i-1}
     \mathrm{diag}(I, \mathbf{R}_i)$), `leftStepOrthogonal`, `leftStepMatrix`,
     `reductionStep` ($\mathbf{G}_i = \mathrm{diag}(I, \mathbf{L}_i) \mathbf{G}_{i-1}
     \mathrm{diag}(I, \mathbf{R}_i)$), and `reductionSeq`.
   * Pointwise two-sided orthogonal equivalence $\mathbf{G}_i = \mathbf{U}_i \mathbf{G}
     \mathbf{V}_i$, preserving singular values and Wishart eigenvalues at every step.
2. **Coordinate measures and Properties 1–6**:
   * `spikedBandedEntryMeasure`, `stepEntryMeasure`, `halfStepEntryMeasure`,
     `map_rightStepMatrix_stepEntryMeasure`, `map_leftStepMatrix_halfStepEntryMeasure`,
     `map_reductionStep_stepEntryMeasure`, and `hasLaw_reductionSeq`, establishing all six
     inductive invariants (Properties 1–6, lines 354–373) for every step $s \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2410_05280.rightStepMatrix`, `Papers.arxiv_2410_05280.leftStepMatrix`,
  `Papers.arxiv_2410_05280.reductionStep`, `Papers.arxiv_2410_05280.reductionSeq`: the two-stage
  inductive Householder reduction $\mathbf{G}_0, \dots, \mathbf{G}_n$.
* `Papers.arxiv_2410_05280.wishartEigenvalues_reductionSeq`,
  `Papers.arxiv_2410_05280.singularValues_reductionSeq`: exact preservation of Wishart eigenvalues
  and singular values across all reduction steps.
* `Papers.arxiv_2410_05280.spikedBandedEntryMeasure`,
  `Papers.arxiv_2410_05280.stepEntryMeasure`,
  `Papers.arxiv_2410_05280.hasLaw_reductionSeq`: inductive entry distribution and joint
  independence of $\mathbf{G}_s$ (Properties 1–6).
* `Papers.arxiv_2410_05280.iIndepFun_entries_reductionSeq`,
  `Papers.arxiv_2410_05280.hasLaw_diag_reductionSeq`,
  `Papers.arxiv_2410_05280.hasLaw_subdiag_gaussian_reductionSeq`,
  `Papers.arxiv_2410_05280.hasLaw_kSubdiag_chi_reductionSeq`,
  `Papers.arxiv_2410_05280.ae_eq_zero_below_kSubdiag_reductionSeq`,
  `Papers.arxiv_2410_05280.ae_eq_zero_above_diag_reductionSeq`,
  `Papers.arxiv_2410_05280.hasLaw_unreduced_gaussian_reductionSeq`: explicit projections of
  Properties 1–6.

## Source correspondence

* `sampling_spiked_wishart_eigenvalues.tex` (`arXiv:2410.05280v1`):
  * Section `Sampling eigenvalues of the k spiked Wishart`
    (`\label{sampling-eigenvalues-of-the-k-spiked-wishart}`, lines 319–374):
    `rightStepOrthogonal`, `rightStepMatrix`, `leftStepOrthogonal`, `leftStepMatrix`,
    `reductionStep`, `reductionSeq`, `wishartEigenvalues_reductionSeq`,
    `singularValues_reductionSeq`, `stepEntryMeasure`, `hasLaw_reductionSeq`,
    `iIndepFun_entries_reductionSeq`, `hasLaw_diag_reductionSeq`,
    `hasLaw_subdiag_gaussian_reductionSeq`, `hasLaw_kSubdiag_chi_reductionSeq`,
    `ae_eq_zero_above_diag_reductionSeq`, `ae_eq_zero_below_kSubdiag_reductionSeq`,
    `hasLaw_unreduced_gaussian_reductionSeq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2410_05280

/-! ### 1. Section 3 inductive reduction sequence `G₀, G₁, ..., Gₙ` -/

section ReductionSequence

variable {m n : ℕ}

/-- The block-embedded right Householder matrix
$\tilde{\mathbf{R}}_s = \begin{bmatrix} I_s & 0 \\ 0 & \mathbf{R}_s \end{bmatrix} \in O(n)$ at
0-indexed step $s$ (corresponding to 1-indexed step $i = s + 1$, lines 322–335). When $s \ge m$ or
$s \ge n$, this is the identity matrix $1$. -/
def rightStepOrthogonal (s : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if h : s < m ∧ s < n then
    blockDiagOneTail h.2 (householderAlign (extractTailVec h.2 (G ⟨s, h.1⟩)))
  else 1

@[simp]
theorem rightStepOrthogonal_transpose (s : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    (rightStepOrthogonal s G)ᵀ = rightStepOrthogonal s G := by
  unfold rightStepOrthogonal
  split_ifs with h
  · rw [blockDiagOneTail_transpose, householderAlign_transpose]
  · exact Matrix.transpose_one

theorem rightStepOrthogonal_mem_orthogonalGroup (s : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    rightStepOrthogonal s G ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  unfold rightStepOrthogonal
  split_ifs with h
  · exact blockDiagOneTail_mem_orthogonalGroup h.2 (householderAlign_mem_orthogonalGroup _)
  · exact Submonoid.one_mem _

/-- The half-step matrix $\mathbf{G}_{i-1}' = \mathbf{G}_{i-1} \mathrm{diag}(I, \mathbf{R}_i)$
(line 334). -/
def rightStepMatrix (s : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  G * rightStepOrthogonal s G

/-- The block-embedded left Householder matrix
$\tilde{\mathbf{L}}_s = \begin{bmatrix} I_{s+k} & 0 \\ 0 & \mathbf{L}_s \end{bmatrix} \in O(m)$ at
0-indexed step $s$ (corresponding to 1-indexed step $i = s + 1$, lines 336–342). In the case where
$s + k \ge m$ (1-indexed $i + k > m$), this is the identity matrix $1$. -/
def leftStepOrthogonal (k s : ℕ) (G' : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  if h : s + k < m ∧ s < n then
    blockDiagOneTail h.1 (householderAlign (extractTailVec h.1 (fun r ↦ G' r ⟨s, h.2⟩)))
  else 1

@[simp]
theorem leftStepOrthogonal_transpose (k s : ℕ) (G' : Matrix (Fin m) (Fin n) ℝ) :
    (leftStepOrthogonal k s G')ᵀ = leftStepOrthogonal k s G' := by
  unfold leftStepOrthogonal
  split_ifs with h
  · rw [blockDiagOneTail_transpose, householderAlign_transpose]
  · exact Matrix.transpose_one

theorem leftStepOrthogonal_mem_orthogonalGroup (k s : ℕ) (G' : Matrix (Fin m) (Fin n) ℝ) :
    leftStepOrthogonal k s G' ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  unfold leftStepOrthogonal
  split_ifs with h
  · exact blockDiagOneTail_mem_orthogonalGroup h.1 (householderAlign_mem_orthogonalGroup _)
  · exact Submonoid.one_mem _

/-- The left-multiplied matrix $\mathrm{diag}(I, \mathbf{L}_i) \mathbf{G}_{i-1}'$
(lines 322–325). -/
def leftStepMatrix (k s : ℕ) (G' : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  leftStepOrthogonal k s G' * G'

/-- One complete step of the inductive $(k+1)$-diagonal reduction:
$\mathbf{G}_{s+1} = \tilde{\mathbf{L}}_s \mathbf{G}_s \tilde{\mathbf{R}}_s$ (lines 321–325). -/
def reductionStep (k s : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  leftStepMatrix k s (rightStepMatrix s G)

/-- The inductive reduction sequence $\mathbf{G}_0, \mathbf{G}_1, \dots, \mathbf{G}_s$ defined by
$\mathbf{G}_0 = \mathbf{G}$ and $\mathbf{G}_{s+1} = \mathrm{reductionStep}\ k\ s\ \mathbf{G}_s$
(lines 319–325). -/
def reductionSeq (k : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => G
  | s + 1 => reductionStep k s (reductionSeq k G s)

@[simp]
theorem reductionSeq_zero (k : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    reductionSeq k G 0 = G := rfl

@[simp]
theorem reductionSeq_succ (k s : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    reductionSeq k G (s + 1) = reductionStep k s (reductionSeq k G s) := rfl

/-- At every step $s$, $\mathbf{G}_s = \mathbf{U}_s \mathbf{G} \mathbf{V}_s$ for some orthogonal
matrices $\mathbf{U}_s \in O(m)$ and $\mathbf{V}_s \in O(n)$ (lines 376–377). -/
theorem exists_orthogonal_mul_mul_orthogonal_reductionSeq (k : ℕ)
    (G : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) :
    ∃ (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ),
      reductionSeq k G s = U.1 * G * V.1 := by
  induction s with
  | zero =>
    refine ⟨1, 1, ?_⟩
    simp
  | succ s ih =>
    rcases ih with ⟨U, V, hGs⟩
    let R : Matrix.orthogonalGroup (Fin n) ℝ :=
      ⟨rightStepOrthogonal s (reductionSeq k G s),
        rightStepOrthogonal_mem_orthogonalGroup s (reductionSeq k G s)⟩
    let L : Matrix.orthogonalGroup (Fin m) ℝ :=
      ⟨leftStepOrthogonal k s (rightStepMatrix s (reductionSeq k G s)),
        leftStepOrthogonal_mem_orthogonalGroup k s (rightStepMatrix s (reductionSeq k G s))⟩
    refine ⟨L * U, V * R, ?_⟩
    change L.1 * (reductionSeq k G s * R.1) = (L * U).1 * G * (V * R).1
    rw [hGs]
    simp [Matrix.mul_assoc]

/-- The singular values of $\mathbf{G}_s$ equal the singular values of $\mathbf{G}$ for every step
$s \in \mathbb{N}$ (lines 377–379). -/
@[simp]
theorem singularValues_reductionSeq (k : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) :
    (Matrix.toEuclideanLin (reductionSeq k G s)).singularValues =
      (Matrix.toEuclideanLin G).singularValues := by
  rcases exists_orthogonal_mul_mul_orthogonal_reductionSeq k G s with ⟨U, V, h⟩
  rw [h, singularValues_orthogonal_mul_mul_orthogonal]

/-- The Wishart eigenvalues of $\mathbf{G}_s \mathbf{G}_s^T$ equal the Wishart eigenvalues of
$\mathbf{W} = \mathbf{G} \mathbf{G}^T$ for every step $s \in \mathbb{N}$ (lines 377–381). -/
@[simp]
theorem wishartEigenvalues_reductionSeq (k : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) :
    wishartEigenvalues (reductionSeq k G s) = wishartEigenvalues G := by
  rcases exists_orthogonal_mul_mul_orthogonal_reductionSeq k G s with ⟨U, V, h⟩
  rw [h, wishartEigenvalues_orthogonal_mul_mul_orthogonal]

/-! ### 2. Coordinate measures and inductive proof of Properties 1–6 -/

/-- The coordinate probability distribution of entry `(r, c)` of the target $(k+1)$-diagonal matrix
$\mathbf{H}$ in Theorem 3.1 (`\label{thm-sample}`, lines 285–297, 0-indexed):
1. on the main diagonal `r.val = c.val`:
   `chiMeasure ((n - c.val : ℕ) : ℝ) (σ r)` ($\sigma_i \chi_{n-i+1}$),
2. on the intermediate subdiagonals `c.val < r.val < c.val + k`:
   `gaussianReal 0 (gaussianVar (σ r))` ($N(0, \sigma_i^2)$ for $i - k < j < i$),
3. on the $k$-th subdiagonal `r.val = c.val + k`:
   `chiMeasure ((m - r.val : ℕ) : ℝ) (σ r)` ($\sigma_i \chi_{m-i+1}$ for $i > k$, $j = i - k$),
4. outside the band (`c.val > r.val` or `r.val > c.val + k`): `Measure.dirac 0`. -/
def spikedBandedEntryMeasure (m n k : ℕ) (σ : Fin m → ℝ) (r : Fin m) (c : Fin n) :
    Measure ℝ :=
  if r.val = c.val then
    chiMeasure ((n - c.val : ℕ) : ℝ) (σ r)
  else if c.val < r.val ∧ r.val < c.val + k then
    gaussianReal 0 (gaussianVar (σ r))
  else if r.val = c.val + k then
    chiMeasure ((m - r.val : ℕ) : ℝ) (σ r)
  else
    Measure.dirac 0

theorem spikedBandedEntryMeasure_def (m n k : ℕ) (σ : Fin m → ℝ) (r : Fin m) (c : Fin n) :
    spikedBandedEntryMeasure m n k σ r c =
      if r.val = c.val then
        chiMeasure ((n - c.val : ℕ) : ℝ) (σ r)
      else if c.val < r.val ∧ r.val < c.val + k then
        gaussianReal 0 (gaussianVar (σ r))
      else if r.val = c.val + k then
        chiMeasure ((m - r.val : ℕ) : ℝ) (σ r)
      else
        Measure.dirac 0 := rfl

/-- For positive standard deviations `σ r > 0`, every `spikedBandedEntryMeasure` coordinate is a
probability measure. -/
theorem isProbabilityMeasure_spikedBandedEntryMeasure {m n k : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ r, 0 < σ r) (r : Fin m) (c : Fin n) :
    IsProbabilityMeasure (spikedBandedEntryMeasure m n k σ r c) := by
  unfold spikedBandedEntryMeasure
  split_ifs
  · exact isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (n - c.val)) (hσ r)
  · infer_instance
  · exact isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (m - r.val)) (hσ r)
  · infer_instance

/-- The coordinate probability distribution of entry `(r, c)` of $\mathbf{G}_s$ after $s$ reduction
steps (Properties 1–5, lines 354–373):
* in the unreduced bottom-right block (`s ≤ r.val ∧ s ≤ c.val`, Property 5):
  `gaussianReal 0 (gaussianVar (σ r))`,
* in all reduced rows and columns (`r.val < s ∨ c.val < s`, Properties 1–4):
  `spikedBandedEntryMeasure m n k σ r c`. -/
def stepEntryMeasure (m n k s : ℕ) (σ : Fin m → ℝ) (r : Fin m) (c : Fin n) :
    Measure ℝ :=
  if s ≤ r.val ∧ s ≤ c.val then
    gaussianReal 0 (gaussianVar (σ r))
  else
    spikedBandedEntryMeasure m n k σ r c

/-- The coordinate probability distribution of entry `(r, c)` of the half-step matrix
$\mathbf{G}_s' = \mathbf{G}_s \tilde{\mathbf{R}}_s$ after row $s$ has been reduced by
$\tilde{\mathbf{R}}_s$ and before column $s$ is reduced by $\tilde{\mathbf{L}}_s$:
* in the remaining unreduced block (`s + 1 ≤ r.val ∧ s ≤ c.val`):
  `gaussianReal 0 (gaussianVar (σ r))`,
* in rows `≤ s` or columns `< s`:
  `spikedBandedEntryMeasure m n k σ r c`. -/
def halfStepEntryMeasure (m n k s : ℕ) (σ : Fin m → ℝ) (r : Fin m) (c : Fin n) :
    Measure ℝ :=
  if s + 1 ≤ r.val ∧ s ≤ c.val then
    gaussianReal 0 (gaussianVar (σ r))
  else
    spikedBandedEntryMeasure m n k σ r c

theorem isProbabilityMeasure_stepEntryMeasure {m n k s : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ r, 0 < σ r) (r : Fin m) (c : Fin n) :
    IsProbabilityMeasure (stepEntryMeasure m n k s σ r c) := by
  unfold stepEntryMeasure
  split_ifs
  · infer_instance
  · exact isProbabilityMeasure_spikedBandedEntryMeasure hσ r c

theorem isProbabilityMeasure_halfStepEntryMeasure {m n k s : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ r, 0 < σ r) (r : Fin m) (c : Fin n) :
    IsProbabilityMeasure (halfStepEntryMeasure m n k s σ r c) := by
  unfold halfStepEntryMeasure
  split_ifs
  · infer_instance
  · exact isProbabilityMeasure_spikedBandedEntryMeasure hσ r c

/-- At step `s = 0`, `stepEntryMeasure` is the initial i.i.d. column Gaussian law
$(\mathbf{G}_0)_{r,c} \sim N(0, \sigma_r^2)$. -/
@[simp]
theorem stepEntryMeasure_zero (m n k : ℕ) (σ : Fin m → ℝ) (r : Fin m) (c : Fin n) :
    stepEntryMeasure m n k 0 σ r c = gaussianReal 0 (gaussianVar (σ r)) := by
  simp [stepEntryMeasure]

/-- Whenever `m ≤ s` or `n ≤ s` (in particular at `s = n`), `stepEntryMeasure m n k s σ` coincides
with `spikedBandedEntryMeasure m n k σ`. -/
theorem stepEntryMeasure_of_ge (m n k s : ℕ) (hs : m ≤ s ∨ n ≤ s) (σ : Fin m → ℝ)
    (r : Fin m) (c : Fin n) :
    stepEntryMeasure m n k s σ r c = spikedBandedEntryMeasure m n k σ r c := by
  unfold stepEntryMeasure
  have hnot : ¬ (s ≤ r.val ∧ s ≤ c.val) := by
    have hr := r.isLt
    have hc := c.isLt
    rcases hs with h | h <;> omega
  exact ite_eq_right hnot

/-- At the terminal step `s = n`,
`stepEntryMeasure m n k n σ = spikedBandedEntryMeasure m n k σ`. -/
@[simp]
theorem stepEntryMeasure_last (m n k : ℕ) (σ : Fin m → ℝ) (r : Fin m) (c : Fin n) :
    stepEntryMeasure m n k n σ r c = spikedBandedEntryMeasure m n k σ r c :=
  stepEntryMeasure_of_ge m n k n (Or.inr le_rfl) σ r c

/-- Above the main diagonal (`r.val < c.val`), `spikedBandedEntryMeasure` is `Measure.dirac 0`
whenever `1 ≤ k`. -/
theorem spikedBandedEntryMeasure_of_lt {m n k : ℕ} (hk : 1 ≤ k) (σ : Fin m → ℝ)
    {r : Fin m} {c : Fin n} (hrc : r.val < c.val) :
    spikedBandedEntryMeasure m n k σ r c = Measure.dirac 0 := by
  unfold spikedBandedEntryMeasure
  have h1 : r.val ≠ c.val := by omega
  have h2 : ¬ (c.val < r.val ∧ r.val < c.val + k) := by omega
  have h3 : r.val ≠ c.val + k := by omega
  simp [h1, h2, h3]

/-- Below the $k$-th subdiagonal (`c.val + k < r.val`), `spikedBandedEntryMeasure` is
`Measure.dirac 0`. -/
theorem spikedBandedEntryMeasure_of_add_lt {m n k : ℕ} (σ : Fin m → ℝ)
    {r : Fin m} {c : Fin n} (hrc : c.val + k < r.val) :
    spikedBandedEntryMeasure m n k σ r c = Measure.dirac 0 := by
  unfold spikedBandedEntryMeasure
  have h1 : r.val ≠ c.val := by omega
  have h2 : ¬ (c.val < r.val ∧ r.val < c.val + k) := by omega
  have h3 : r.val ≠ c.val + k := by omega
  simp [h1, h2, h3]

/-- **First half-step distributional theorem**: `rightStepMatrix s` pushes
`matrixPiMeasure (stepEntryMeasure m n k s σ)` forward to
`matrixPiMeasure (halfStepEntryMeasure m n k s σ)`. -/
theorem map_rightStepMatrix_stepEntryMeasure {m n k : ℕ} (hk : 1 ≤ k) (s : ℕ)
    {σ : Fin m → ℝ} (hσ : ∀ r, 0 < σ r) :
    (matrixPiMeasure (stepEntryMeasure m n k s σ)).map (rightStepMatrix s) =
      matrixPiMeasure (halfStepEntryMeasure m n k s σ) := by
  let _ : ∀ r c, IsProbabilityMeasure (stepEntryMeasure m n k s σ r c) :=
    isProbabilityMeasure_stepEntryMeasure hσ
  by_cases h : s < m ∧ s < n
  · have hfn : rightStepMatrix s = pivotTailHouseholder (N := n) ⟨s, h.1⟩ h.2 := by
      funext G
      ext r c
      simp only [rightStepMatrix, rightStepOrthogonal, dite_eq_left h]
      rfl
    rw [hfn]
    have hp : ∀ c : Fin n, s ≤ c.val →
        stepEntryMeasure m n k s σ ⟨s, h.1⟩ c =
          gaussianReal 0 (gaussianVar (σ ⟨s, h.1⟩)) := fun c hc ↦ by
      simp [stepEntryMeasure, hc]
    have hother : ∀ r : Fin m, r ≠ ⟨s, h.1⟩ →
        (∀ c : Fin n, s ≤ c.val → stepEntryMeasure m n k s σ r c = Measure.dirac 0) ∨
        (∃ σ_r : ℝ, ∀ c : Fin n, s ≤ c.val →
          stepEntryMeasure m n k s σ r c = gaussianReal 0 (gaussianVar σ_r)) := by
      intro r hr
      have hr_ne : r.val ≠ s := fun heq ↦ hr (Fin.ext heq)
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · left
        intro c hc
        have hnot : ¬ (s ≤ r.val ∧ s ≤ c.val) := by omega
        rw [stepEntryMeasure, ite_eq_right hnot]
        exact spikedBandedEntryMeasure_of_lt hk σ (by omega)
      · right
        refine ⟨σ r, fun c hc ↦ ?_⟩
        have hand : s ≤ r.val ∧ s ≤ c.val := ⟨by omega, hc⟩
        simp [stepEntryMeasure, hand]
    rw [map_pivot_tail_householder_pi ⟨s, h.1⟩ h.2 (stepEntryMeasure m n k s σ)
      (hσ ⟨s, h.1⟩) hp hother]
    congr 1; funext r c
    by_cases hr : r = ⟨s, h.1⟩
    · subst hr
      simp only [ite_true]
      by_cases hcs : c.val < s
      · have h1 : ¬ (s ≤ (⟨s, h.1⟩ : Fin m).val ∧ s ≤ c.val) := by dsimp; omega
        have h2 : ¬ (s + 1 ≤ (⟨s, h.1⟩ : Fin m).val ∧ s ≤ c.val) := by dsimp; omega
        rw [ite_eq_left hcs, stepEntryMeasure, halfStepEntryMeasure,
          ite_eq_right h1, ite_eq_right h2]
      · by_cases hce : c.val = s
        · have h2 : ¬ (s + 1 ≤ (⟨s, h.1⟩ : Fin m).val ∧ s ≤ c.val) := by dsimp; omega
          rw [ite_eq_right hcs, ite_eq_left hce, halfStepEntryMeasure, ite_eq_right h2]
          unfold spikedBandedEntryMeasure
          simp [hce]
        · have hgt : (⟨s, h.1⟩ : Fin m).val < c.val := by dsimp; omega
          have h2 : ¬ (s + 1 ≤ (⟨s, h.1⟩ : Fin m).val ∧ s ≤ c.val) := by dsimp; omega
          rw [ite_eq_right hcs, ite_eq_right hce, halfStepEntryMeasure, ite_eq_right h2,
            spikedBandedEntryMeasure_of_lt hk σ hgt]
    · rw [ite_eq_right hr]
      have hr_ne : r.val ≠ s := fun heq ↦ hr (Fin.ext heq)
      simp only [stepEntryMeasure, halfStepEntryMeasure]
      have hiff : (s ≤ r.val ∧ s ≤ c.val) ↔ (s + 1 ≤ r.val ∧ s ≤ c.val) := by omega
      by_cases hc : s + 1 ≤ r.val ∧ s ≤ c.val
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  · have hid : rightStepMatrix (m := m) (n := n) s = id := by
      funext G
      simp [rightStepMatrix, rightStepOrthogonal, h]
    rw [hid, Measure.map_id]
    congr 1; funext r c
    simp only [stepEntryMeasure, halfStepEntryMeasure]
    have hr := r.isLt
    have hc := c.isLt
    have h1 : ¬ (s ≤ r.val ∧ s ≤ c.val) := by omega
    have h2 : ¬ (s + 1 ≤ r.val ∧ s ≤ c.val) := by omega
    rw [ite_eq_right h1, ite_eq_right h2]

/-- **Second half-step distributional theorem**: `leftStepMatrix k s` pushes
`matrixPiMeasure (halfStepEntryMeasure m n k s σ)` forward to
`matrixPiMeasure (stepEntryMeasure m n k (s + 1) σ)` whenever `σ r = 1` for all `k ≤ r.val`. -/
theorem map_leftStepMatrix_halfStepEntryMeasure {m n k : ℕ} (hk : 1 ≤ k) (s : ℕ)
    {σ : Fin m → ℝ} (hσ : ∀ r, 0 < σ r) (hspike : ∀ r : Fin m, k ≤ r.val → σ r = 1) :
    (matrixPiMeasure (halfStepEntryMeasure m n k s σ)).map (leftStepMatrix k s) =
      matrixPiMeasure (stepEntryMeasure m n k (s + 1) σ) := by
  let _ : ∀ r c, IsProbabilityMeasure (halfStepEntryMeasure m n k s σ r c) :=
    isProbabilityMeasure_halfStepEntryMeasure hσ
  let _ : ∀ r c, IsProbabilityMeasure (stepEntryMeasure m n k (s + 1) σ r c) :=
    isProbabilityMeasure_stepEntryMeasure hσ
  by_cases h : s + k < m ∧ s < n
  · -- Reduce left multiplication on `G'` to right multiplication on `G'ᵀ`.
    let μT : Fin n → Fin m → Measure ℝ := fun c r ↦ halfStepEntryMeasure m n k s σ r c
    have hleft_eq : leftStepMatrix (m := m) (n := n) k s =
        Matrix.transpose ∘ pivotTailHouseholder (N := m) ⟨s, h.2⟩ h.1 ∘ Matrix.transpose := by
      funext G'
      have hsymm : (leftStepOrthogonal k s G' * G')ᵀ = G'ᵀ * leftStepOrthogonal k s G' := by
        rw [Matrix.transpose_mul, leftStepOrthogonal_transpose]
      rw [← Matrix.transpose_transpose (leftStepMatrix k s G')]
      change (leftStepOrthogonal k s G' * G')ᵀᵀ = (pivotTailHouseholder ⟨s, h.2⟩ h.1 G'ᵀ)ᵀ
      rw [hsymm]
      congr 1
      ext c r
      simp only [pivotTailHouseholder_apply, leftStepOrthogonal, dite_eq_left h]
      rfl
    have hright_meas : Measurable (pivotTailHouseholder (N := m) ⟨s, h.2⟩ h.1) :=
      measurable_pivotTailHouseholder ⟨s, h.2⟩ h.1
    have htr1 :
        Measurable (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) :=
      measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun r ↦
        (measurable_pi_apply c).comp (measurable_pi_apply r)
    have htr2 :
        Measurable (Matrix.transpose : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
      measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦
        (measurable_pi_apply r).comp (measurable_pi_apply c)
    have htr_map :
        (matrixPiMeasure (halfStepEntryMeasure m n k s σ)).map Matrix.transpose =
          matrixPiMeasure μT :=
      map_transpose_matrixPiMeasure (halfStepEntryMeasure m n k s σ)
    rw [hleft_eq, ← Measure.map_map htr2 (hright_meas.comp htr1),
      ← Measure.map_map hright_meas htr1, htr_map]
    have hp : ∀ r : Fin m, s + k ≤ r.val →
        μT ⟨s, h.2⟩ r = gaussianReal 0 (gaussianVar 1) := fun r hr ↦ by
      dsimp [μT, halfStepEntryMeasure]
      have hand : s + 1 ≤ r.val ∧ s ≤ (⟨s, h.2⟩ : Fin n).val := ⟨by omega, le_rfl⟩
      rw [ite_eq_left hand, hspike r (by omega)]
    have hother : ∀ c : Fin n, c ≠ ⟨s, h.2⟩ →
        (∀ r : Fin m, s + k ≤ r.val → μT c r = Measure.dirac 0) ∨
        (∃ σ_c : ℝ, ∀ r : Fin m, s + k ≤ r.val →
          μT c r = gaussianReal 0 (gaussianVar σ_c)) := by
      intro c hc
      have hc_ne : c.val ≠ s := fun heq ↦ hc (Fin.ext heq)
      rcases lt_or_gt_of_ne hc_ne with hlt | hgt
      · left
        intro r hr
        dsimp [μT, halfStepEntryMeasure]
        have hnot : ¬ (s + 1 ≤ r.val ∧ s ≤ c.val) := by omega
        rw [ite_eq_right hnot]
        exact spikedBandedEntryMeasure_of_add_lt σ (by omega)
      · right
        refine ⟨1, fun r hr ↦ ?_⟩
        dsimp [μT, halfStepEntryMeasure]
        have hand : s + 1 ≤ r.val ∧ s ≤ c.val := ⟨by omega, by omega⟩
        rw [ite_eq_left hand, hspike r (by omega)]
    let _ : ∀ i j, IsProbabilityMeasure
        ((fun i j ↦
          if i = (⟨s, h.2⟩ : Fin n) then
            if j.val < s + k then μT ⟨s, h.2⟩ j
            else if j.val = s + k then chiMeasure ((m - (s + k) : ℕ) : ℝ) 1
            else Measure.dirac 0
          else μT i j) i j) := fun i j ↦ by
      dsimp
      split_ifs
      · infer_instance
      · exact isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) zero_lt_one
      · infer_instance
      · infer_instance
    rw [map_pivot_tail_householder_pi ⟨s, h.2⟩ h.1 μT zero_lt_one hp hother,
      map_transpose_matrixPiMeasure]
    congr 1; funext r c
    by_cases hc : c = ⟨s, h.2⟩
    · subst hc
      simp only [ite_true, μT]
      have hnot_s1 : ¬ (s + 1 ≤ r.val ∧ s + 1 ≤ (⟨s, h.2⟩ : Fin n).val) := by
        dsimp; omega
      rw [stepEntryMeasure, ite_eq_right hnot_s1]
      by_cases hlt : r.val < s + k
      · rw [ite_eq_left hlt]
        by_cases hrs : s + 1 ≤ r.val
        · have hand : s + 1 ≤ r.val ∧ s ≤ (⟨s, h.2⟩ : Fin n).val := ⟨hrs, le_rfl⟩
          rw [halfStepEntryMeasure, ite_eq_left hand]
          unfold spikedBandedEntryMeasure
          have h1 : r.val ≠ (⟨s, h.2⟩ : Fin n).val := by dsimp; omega
          have h2 : (⟨s, h.2⟩ : Fin n).val < r.val ∧ r.val < (⟨s, h.2⟩ : Fin n).val + k :=
            ⟨by dsimp; omega, hlt⟩
          rw [ite_eq_right h1, ite_eq_left h2]
        · have hnot : ¬ (s + 1 ≤ r.val ∧ s ≤ (⟨s, h.2⟩ : Fin n).val) := by
            dsimp; omega
          rw [halfStepEntryMeasure, ite_eq_right hnot]
      · rw [ite_eq_right hlt]
        by_cases heq : r.val = s + k
        · rw [ite_eq_left heq]
          unfold spikedBandedEntryMeasure
          have h1 : r.val ≠ (⟨s, h.2⟩ : Fin n).val := by dsimp; omega
          have h2 : ¬ ((⟨s, h.2⟩ : Fin n).val < r.val ∧ r.val < (⟨s, h.2⟩ : Fin n).val + k) := by
            dsimp; omega
          have h3 : r.val = (⟨s, h.2⟩ : Fin n).val + k := heq
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, heq, hspike r (by omega)]
        · rw [ite_eq_right heq, spikedBandedEntryMeasure_of_add_lt σ (by dsimp; omega)]
    · rw [ite_eq_right hc]
      dsimp [μT, halfStepEntryMeasure, stepEntryMeasure]
      have hc_ne : c.val ≠ s := fun heq ↦ hc (Fin.ext heq)
      have hiff : (s + 1 ≤ r.val ∧ s ≤ c.val) ↔ (s + 1 ≤ r.val ∧ s + 1 ≤ c.val) := by omega
      by_cases hand : s + 1 ≤ r.val ∧ s + 1 ≤ c.val
      · rw [ite_eq_left (hiff.mpr hand), ite_eq_left hand]
      · rw [ite_eq_right (mt hiff.mp hand), ite_eq_right hand]
  · have hid : leftStepMatrix (m := m) (n := n) k s = id := by
      funext G'
      simp [leftStepMatrix, leftStepOrthogonal, h]
    rw [hid, Measure.map_id]
    congr 1; funext r c
    simp only [halfStepEntryMeasure, stepEntryMeasure]
    have hr := r.isLt
    have hc := c.isLt
    by_cases hs_n : s < n
    · have hsk_m : m ≤ s + k := by omega
      by_cases hcs : c.val = s
      · have hnot2 : ¬ (s + 1 ≤ r.val ∧ s + 1 ≤ c.val) := by omega
        rw [ite_eq_right hnot2]
        by_cases hrs : s + 1 ≤ r.val
        · have hand1 : s + 1 ≤ r.val ∧ s ≤ c.val := ⟨hrs, by omega⟩
          rw [ite_eq_left hand1]
          unfold spikedBandedEntryMeasure
          have h1 : r.val ≠ c.val := by omega
          have h2 : c.val < r.val ∧ r.val < c.val + k := ⟨by omega, by omega⟩
          rw [ite_eq_right h1, ite_eq_left h2]
        · have hnot1 : ¬ (s + 1 ≤ r.val ∧ s ≤ c.val) := by omega
          rw [ite_eq_right hnot1]
      · have hiff : (s + 1 ≤ r.val ∧ s ≤ c.val) ↔ (s + 1 ≤ r.val ∧ s + 1 ≤ c.val) := by omega
        by_cases hand : s + 1 ≤ r.val ∧ s + 1 ≤ c.val
        · rw [ite_eq_left (hiff.mpr hand), ite_eq_left hand]
        · rw [ite_eq_right (mt hiff.mp hand), ite_eq_right hand]
    · have h1 : ¬ (s + 1 ≤ r.val ∧ s ≤ c.val) := by omega
      have h2 : ¬ (s + 1 ≤ r.val ∧ s + 1 ≤ c.val) := by omega
      rw [ite_eq_right h1, ite_eq_right h2]

/-- Measurability of `rightStepMatrix s`. -/
@[fun_prop]
theorem measurable_rightStepMatrix (s : ℕ) :
    Measurable (rightStepMatrix (m := m) (n := n) s) := by
  by_cases h : s < m ∧ s < n
  · have hfn : rightStepMatrix s = pivotTailHouseholder (N := n) ⟨s, h.1⟩ h.2 := by
      funext G; ext r c; simp only [rightStepMatrix, rightStepOrthogonal, dite_eq_left h]; rfl
    rw [hfn]
    exact measurable_pivotTailHouseholder ⟨s, h.1⟩ h.2
  · have hid : rightStepMatrix (m := m) (n := n) s = id := by
      funext G; simp [rightStepMatrix, rightStepOrthogonal, h]
    rw [hid]
    exact measurable_id

/-- Measurability of `leftStepMatrix k s`. -/
@[fun_prop]
theorem measurable_leftStepMatrix (k s : ℕ) :
    Measurable (leftStepMatrix (m := m) (n := n) k s) := by
  by_cases h : s + k < m ∧ s < n
  · have hleft_eq : leftStepMatrix (m := m) (n := n) k s =
        Matrix.transpose ∘ pivotTailHouseholder (N := m) ⟨s, h.2⟩ h.1 ∘ Matrix.transpose := by
      funext G'
      have hsymm : (leftStepOrthogonal k s G' * G')ᵀ = G'ᵀ * leftStepOrthogonal k s G' := by
        rw [Matrix.transpose_mul, leftStepOrthogonal_transpose]
      rw [← Matrix.transpose_transpose (leftStepMatrix k s G')]
      change (leftStepOrthogonal k s G' * G')ᵀᵀ = (pivotTailHouseholder ⟨s, h.2⟩ h.1 G'ᵀ)ᵀ
      rw [hsymm]
      congr 1
      ext c r
      simp only [pivotTailHouseholder_apply, leftStepOrthogonal, dite_eq_left h]
      rfl
    have htr1 :
        Measurable (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) :=
      measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun r ↦
        (measurable_pi_apply c).comp (measurable_pi_apply r)
    have htr2 :
        Measurable (Matrix.transpose : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
      measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦
        (measurable_pi_apply r).comp (measurable_pi_apply c)
    rw [hleft_eq]
    exact htr2.comp ((measurable_pivotTailHouseholder ⟨s, h.2⟩ h.1).comp htr1)
  · have hid : leftStepMatrix (m := m) (n := n) k s = id := by
      funext G'; simp [leftStepMatrix, leftStepOrthogonal, h]
    rw [hid]
    exact measurable_id

/-- Measurability of `reductionStep k s`. -/
@[fun_prop]
theorem measurable_reductionStep (k s : ℕ) :
    Measurable (reductionStep (m := m) (n := n) k s) :=
  (measurable_leftStepMatrix k s).comp (measurable_rightStepMatrix s)

/-- Measurability of `G ↦ reductionSeq k G s`. -/
@[fun_prop]
theorem measurable_reductionSeq (k s : ℕ) :
    Measurable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ reductionSeq k G s) := by
  induction s with
  | zero => exact measurable_id
  | succ s ih => exact (measurable_reductionStep k s).comp ih

/-- **Single-step distributional theorem**: `reductionStep k s` pushes
`matrixPiMeasure (stepEntryMeasure m n k s σ)` forward to
`matrixPiMeasure (stepEntryMeasure m n k (s + 1) σ)`. -/
theorem map_reductionStep_stepEntryMeasure {m n k : ℕ} (hk : 1 ≤ k) (s : ℕ)
    {σ : Fin m → ℝ} (hσ : ∀ r, 0 < σ r) (hspike : ∀ r : Fin m, k ≤ r.val → σ r = 1) :
    (matrixPiMeasure (stepEntryMeasure m n k s σ)).map (reductionStep k s) =
      matrixPiMeasure (stepEntryMeasure m n k (s + 1) σ) := by
  have hcomp : reductionStep (m := m) (n := n) k s = leftStepMatrix k s ∘ rightStepMatrix s := rfl
  rw [hcomp, ← Measure.map_map (measurable_leftStepMatrix k s) (measurable_rightStepMatrix s),
    map_rightStepMatrix_stepEntryMeasure hk s hσ,
    map_leftStepMatrix_halfStepEntryMeasure hk s hσ hspike]

/-- **Inductive distributional theorem for $\mathbf{G}_s$ (lines 351–374).**
If $\mathbf{G} : \Omega \to \mathrm{Matrix}(\mathrm{Fin}\ m)(\mathrm{Fin}\ n)\ \mathbb{R}$ has
independent entries $(\mathbf{G})_{r,c} \sim N(0, \sigma_r^2)$ with $\sigma_r > 0$, $\sigma_r = 1$
for $r \ge k$, and $k \ge 1$, then for every step $s \in \mathbb{N}$,
$\mathbf{G}_s(\omega) = \mathrm{reductionSeq}\ k\ (\mathbf{G}\ \omega)\ s$ has joint law
`matrixPiMeasure (stepEntryMeasure m n k s σ)`. -/
theorem hasLaw_reductionSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n k : ℕ} (hk : 1 ≤ k) {σ : Fin m → ℝ} (hσ : ∀ r, 0 < σ r)
    (hspike : ∀ r : Fin m, k ≤ r.val → σ r = 1)
    {G : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hG : HasLaw G (matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))) P)
    (s : ℕ) :
    HasLaw (fun ω ↦ reductionSeq k (G ω) s)
      (matrixPiMeasure (stepEntryMeasure m n k s σ)) P := by
  induction s with
  | zero =>
    have h0 : stepEntryMeasure m n k 0 σ =
        fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)) :=
      funext fun r ↦ funext fun c ↦ stepEntryMeasure_zero m n k σ r c
    simpa [h0] using hG
  | succ s ih =>
    exact (HasLaw.mk (measurable_reductionStep k s).aemeasurable
      (map_reductionStep_stepEntryMeasure hk s hσ hspike)).fun_comp ih

/-! ### 3. Explicit projections of the six inductive properties of $\mathbf{G}_s$ (lines 354–373) -/

section SixProperties

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {m n k : ℕ} {σ : Fin m → ℝ} {G : Ω → Matrix (Fin m) (Fin n) ℝ}

/-- **Property 6 (line 372)**: All entries of $\mathbf{G}_s$ are mutually independent of each
other. -/
theorem iIndepFun_entries_reductionSeq (hk : 1 ≤ k) (hσ : ∀ r, 0 < σ r)
    (hspike : ∀ r : Fin m, k ≤ r.val → σ r = 1)
    (hG : HasLaw G (matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))) P)
    (s : ℕ) :
    iIndepFun (fun (idx : Fin m × Fin n) ω ↦ reductionSeq k (G ω) s idx.1 idx.2) P := by
  let _ : ∀ r c, IsProbabilityMeasure (stepEntryMeasure m n k s σ r c) :=
    isProbabilityMeasure_stepEntryMeasure hσ
  exact ((hasLaw_matrixPiMeasure_iff (stepEntryMeasure m n k s σ)).mp
    (hasLaw_reductionSeq hk hσ hspike hG s)).1

/-- Marginal law of entry `(r, c)` of $\mathbf{G}_s$ at step $s$. -/
private theorem hasLaw_entry_reductionSeq (hk : 1 ≤ k) (hσ : ∀ r, 0 < σ r)
    (hspike : ∀ r : Fin m, k ≤ r.val → σ r = 1)
    (hG : HasLaw G (matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))) P)
    (s : ℕ) (r : Fin m) (c : Fin n) :
    HasLaw (fun ω ↦ reductionSeq k (G ω) s r c) (stepEntryMeasure m n k s σ r c) P := by
  let _ : ∀ r c, IsProbabilityMeasure (stepEntryMeasure m n k s σ r c) :=
    isProbabilityMeasure_stepEntryMeasure hσ
  exact ((hasLaw_matrixPiMeasure_iff (stepEntryMeasure m n k s σ)).mp
    (hasLaw_reductionSeq hk hσ hspike hG s)).2 r c

/-- **Property 1 (line 358)**: For $j < s$, $(\mathbf{G}_s)_{j,j}$ is $\sigma_j \chi_{n - j}$
distributed (`chiMeasure ((n - c.val : ℕ) : ℝ) (σ r)`). -/
theorem hasLaw_diag_reductionSeq (hk : 1 ≤ k) (hσ : ∀ r, 0 < σ r)
    (hspike : ∀ r : Fin m, k ≤ r.val → σ r = 1)
    (hG : HasLaw G (matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))) P)
    (s : ℕ) {r : Fin m} {c : Fin n} (hc : c.val < s) (hrc : r.val = c.val) :
    HasLaw (fun ω ↦ reductionSeq k (G ω) s r c)
      (chiMeasure ((n - c.val : ℕ) : ℝ) (σ r)) P := by
  have hentry := hasLaw_entry_reductionSeq hk hσ hspike hG s r c
  have hnot : ¬ (s ≤ r.val ∧ s ≤ c.val) := by omega
  rwa [stepEntryMeasure, ite_eq_right hnot, spikedBandedEntryMeasure, ite_eq_left hrc] at hentry

/-- **Property 2 (lines 360–361)**: For $j < s$ and $j < r < j + k$ (i.e. $r = j + \ell$ with
$1 \le \ell < k$), $(\mathbf{G}_s)_{r,j}$ is $N(0, \sigma_r^2)$ distributed. -/
theorem hasLaw_subdiag_gaussian_reductionSeq (hk : 1 ≤ k) (hσ : ∀ r, 0 < σ r)
    (hspike : ∀ r : Fin m, k ≤ r.val → σ r = 1)
    (hG : HasLaw G (matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))) P)
    (s : ℕ) {r : Fin m} {c : Fin n} (hc : c.val < s)
    (h1 : c.val < r.val) (h2 : r.val < c.val + k) :
    HasLaw (fun ω ↦ reductionSeq k (G ω) s r c) (gaussianReal 0 (gaussianVar (σ r))) P := by
  have hentry := hasLaw_entry_reductionSeq hk hσ hspike hG s r c
  have hnot : ¬ (s ≤ r.val ∧ s ≤ c.val) := by omega
  have hne : r.val ≠ c.val := by omega
  rwa [stepEntryMeasure, ite_eq_right hnot, spikedBandedEntryMeasure, ite_eq_right hne,
    ite_eq_left ⟨h1, h2⟩] at hentry

/-- **Property 3 (lines 363–364)**: For $j < s$ and $r = j + k$, $(\mathbf{G}_s)_{j+k, j}$ is
$\sigma_{j+k} \chi_{m - (j + k)}$ distributed (`chiMeasure ((m - r.val : ℕ) : ℝ) (σ r)`). -/
theorem hasLaw_kSubdiag_chi_reductionSeq (hk : 1 ≤ k) (hσ : ∀ r, 0 < σ r)
    (hspike : ∀ r : Fin m, k ≤ r.val → σ r = 1)
    (hG : HasLaw G (matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))) P)
    (s : ℕ) {r : Fin m} {c : Fin n} (hc : c.val < s) (hrc : r.val = c.val + k) :
    HasLaw (fun ω ↦ reductionSeq k (G ω) s r c)
      (chiMeasure ((m - r.val : ℕ) : ℝ) (σ r)) P := by
  have hentry := hasLaw_entry_reductionSeq hk hσ hspike hG s r c
  have hnot : ¬ (s ≤ r.val ∧ s ≤ c.val) := by omega
  have hne : r.val ≠ c.val := by omega
  have hnot_mid : ¬ (c.val < r.val ∧ r.val < c.val + k) := by omega
  rwa [stepEntryMeasure, ite_eq_right hnot, spikedBandedEntryMeasure, ite_eq_right hne,
    ite_eq_right hnot_mid, ite_eq_left hrc] at hentry

/-- **Property 4, part 1 (line 367)**: For $j < s$ and $r > j + k$, $(\mathbf{G}_s)_{r, j} = 0$
almost surely. -/
theorem ae_eq_zero_below_kSubdiag_reductionSeq (hk : 1 ≤ k) (hσ : ∀ r, 0 < σ r)
    (hspike : ∀ r : Fin m, k ≤ r.val → σ r = 1)
    (hG : HasLaw G (matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))) P)
    (s : ℕ) {r : Fin m} {c : Fin n} (hc : c.val < s) (hrc : c.val + k < r.val) :
    ∀ᵐ ω ∂P, reductionSeq k (G ω) s r c = 0 := by
  have hentry := hasLaw_entry_reductionSeq hk hσ hspike hG s r c
  have hnot : ¬ (s ≤ r.val ∧ s ≤ c.val) := by omega
  rw [stepEntryMeasure, ite_eq_right hnot, spikedBandedEntryMeasure_of_add_lt σ hrc] at hentry
  exact (hentry.ae_iff (by fun_prop : Measurable fun x : ℝ ↦ x = 0)).mpr (by simp)

/-- **Property 4, part 2 (line 367)**: For $r < s$ and $c > r$, $(\mathbf{G}_s)_{r, c} = 0$
almost surely. -/
theorem ae_eq_zero_above_diag_reductionSeq (hk : 1 ≤ k) (hσ : ∀ r, 0 < σ r)
    (hspike : ∀ r : Fin m, k ≤ r.val → σ r = 1)
    (hG : HasLaw G (matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))) P)
    (s : ℕ) {r : Fin m} {c : Fin n} (hr : r.val < s) (hrc : r.val < c.val) :
    ∀ᵐ ω ∂P, reductionSeq k (G ω) s r c = 0 := by
  have hentry := hasLaw_entry_reductionSeq hk hσ hspike hG s r c
  have hnot : ¬ (s ≤ r.val ∧ s ≤ c.val) := by omega
  rw [stepEntryMeasure, ite_eq_right hnot, spikedBandedEntryMeasure_of_lt hk σ hrc] at hentry
  exact (hentry.ae_iff (by fun_prop : Measurable fun x : ℝ ↦ x = 0)).mpr (by simp)

/-- **Property 5 (lines 369–370)**: For $r \ge s$ and $c \ge s$, $(\mathbf{G}_s)_{r, c}$ is
$N(0, \sigma_r^2)$ distributed. -/
theorem hasLaw_unreduced_gaussian_reductionSeq (hk : 1 ≤ k) (hσ : ∀ r, 0 < σ r)
    (hspike : ∀ r : Fin m, k ≤ r.val → σ r = 1)
    (hG : HasLaw G (matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))) P)
    (s : ℕ) {r : Fin m} {c : Fin n} (hr : s ≤ r.val) (hc : s ≤ c.val) :
    HasLaw (fun ω ↦ reductionSeq k (G ω) s r c) (gaussianReal 0 (gaussianVar (σ r))) P := by
  have hentry := hasLaw_entry_reductionSeq hk hσ hspike hG s r c
  rwa [stepEntryMeasure, ite_eq_left ⟨hr, hc⟩] at hentry

end SixProperties

end ReductionSequence

end Papers.arxiv_2410_05280
