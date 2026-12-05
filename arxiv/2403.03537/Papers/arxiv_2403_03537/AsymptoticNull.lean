module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Harsha, Jithin Ravi, Tobias Koch, "On
   the Second-Order Asymptotics of the Hoeffding Test and Other Divergence Tests",
   arXiv:2403.03537, https://arxiv.org/abs/2403.03537, DOI:
   https://doi.org/10.1109/tit.2025.3588194. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03537.Divergence
public import Papers.arxiv_2403_03537.EmpiricalCLT
public import Papers.arxiv_2403_03537.GeneralizedChiSquare

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Divergence Test Error Probabilities and Null Generalized Chi-Square Convergence

Acceptance regions $\mathcal{A}_n^D(r)$, Type-I and Type-II error probabilities
$\alpha_n(\mathcal{C}_n^D(r))$ and $\beta_n(\mathcal{C}_n^D(r))$, null spectral weights
$\bm{\lambda} = \mathrm{spec}(\bm{\Sigma}_{\mathbf{P}}^{-1/2} \bm{A}_{D,\mathbf{P}}
\bm{\Sigma}_{\mathbf{P}}^{-1/2})$, asymptotic generalized chi-square convergence of
$n D(\tilde{P}_{Z^n} \Vert P)$, and uniform Pólya tail approximation (`Lemma \ref{convgdiv}`,
`arXiv:2403.03537`).

## Main declarations

* `Papers.«arxiv-2403.03537».divergenceAcceptSet`, `divergenceTypeIError`,
  `divergenceTypeIIError`, `divergenceTypeIError_nonneg`, `divergenceTypeIError_le_one`,
  `divergenceTypeIIError_nonneg`, `divergenceTypeIIError_le_one`,
  `antitone_divergenceTypeIError`, `monotone_divergenceTypeIIError`,
  `divergenceTypeIError_eq_measureReal_ge`, `divergenceTypeIIError_eq_sum_pmfTypeClass`.
* `Papers.«arxiv-2403.03537».nullDivSpectrum`, `nullDivSpectrum_pos`,
  `nullDivSpectrum_eq_const_of_matrix_eq`, `genChiSqTail_nullDivSpectrum_of_matrix_eq`.
* `Papers.«arxiv-2403.03537».scaledDivStat`, `isLittleOInProb_scaledDivStat_sub_quadForm`,
  `tendstoInDistribution_scaledDivStat`, `exists_uniform_nullDivTail_bound`.

## Source correspondence

* `model.tex`: `\eqref{alpha_mc}`, `\eqref{eq:beta_mc}` (lines 19–24, 167–184).
* `results.tex`: `Lemma \ref{convgdiv}`, `\eqref{eq:betdiv}` (lines 16–23, 83–86).
* `apdxA_divcon.tex`: `\eqref{eq:divstat}`–`\eqref{eq:ratediv2d}` (lines 1–97).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_03537

/-! ### 1. Divergence test acceptance regions and Type-I / Type-II error probabilities -/

section DivergenceTestErrors

/-- Acceptance region $\mathcal{A}_n^D(r) = \{ z^n : D(\tilde{P}_{z^n} \Vert P) < r \}$ of the
divergence test (`model.tex:177`). -/
def divergenceAcceptSet {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k)
    (r : ℝ) (n : ℕ) : Set (Fin n → Fin k) :=
  { z | divergenceExt hk D (empiricalPMF (by omega) n z) P < ENNReal.ofReal r }

/-- Definitional expansion of `divergenceAcceptSet`. -/
theorem divergenceAcceptSet_def {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k)
    (r : ℝ) (n : ℕ) :
    divergenceAcceptSet hk D P r n =
      { z | divergenceExt hk D (empiricalPMF (by omega) n z) P < ENNReal.ofReal r } := by
  rw [divergenceAcceptSet]

@[simp, grind =]
theorem mem_divergenceAcceptSet_iff {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (P : PosPMF k) (r : ℝ) (n : ℕ) (z : Fin n → Fin k) :
    z ∈ divergenceAcceptSet hk D P r n ↔
      divergenceExt hk D (empiricalPMF (by omega) n z) P < ENNReal.ofReal r :=
  Iff.rfl

/-- Type-I error probability $\alpha_n(\mathcal{C}_n^D(r)) = P^n(\mathcal{A}_n^D(r)^c)$ under
the null distribution `P` (`model.tex:21, 181`). -/
def divergenceTypeIError {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k)
    (r : ℝ) (n : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin n ↦ P.toPMF.toMeasure).real (divergenceAcceptSet hk D P r n)ᶜ

/-- Definitional expansion of `divergenceTypeIError`. -/
theorem divergenceTypeIError_def {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k)
    (r : ℝ) (n : ℕ) :
    divergenceTypeIError hk D P r n =
      (Measure.pi fun _ : Fin n ↦ P.toPMF.toMeasure).real (divergenceAcceptSet hk D P r n)ᶜ := by
  rw [divergenceTypeIError]

/-- Type-II error probability $\beta_n(\mathcal{C}_n^D(r)) = Q^n(\mathcal{A}_n^D(r))$ under
the alternative distribution `Q` (`model.tex:22, 182`). -/
def divergenceTypeIIError {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (P Q : PosPMF k)
    (r : ℝ) (n : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin n ↦ Q.toPMF.toMeasure).real (divergenceAcceptSet hk D P r n)

/-- Definitional expansion of `divergenceTypeIIError`. -/
theorem divergenceTypeIIError_def {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (P Q : PosPMF k) (r : ℝ) (n : ℕ) :
    divergenceTypeIIError hk D P Q r n =
      (Measure.pi fun _ : Fin n ↦ Q.toPMF.toMeasure).real (divergenceAcceptSet hk D P r n) := by
  rw [divergenceTypeIIError]

/-- Type-I error probability is nonnegative. -/
theorem divergenceTypeIError_nonneg {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (P : PosPMF k) (r : ℝ) (n : ℕ) : 0 ≤ divergenceTypeIError hk D P r n :=
  measureReal_nonneg

/-- Type-I error probability is at most `1`. -/
theorem divergenceTypeIError_le_one {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (P : PosPMF k) (r : ℝ) (n : ℕ) : divergenceTypeIError hk D P r n ≤ 1 :=
  measureReal_le_one

/-- Type-II error probability is nonnegative. -/
theorem divergenceTypeIIError_nonneg {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (P Q : PosPMF k) (r : ℝ) (n : ℕ) : 0 ≤ divergenceTypeIIError hk D P Q r n :=
  measureReal_nonneg

/-- Type-II error probability is at most `1`. -/
theorem divergenceTypeIIError_le_one {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (P Q : PosPMF k) (r : ℝ) (n : ℕ) : divergenceTypeIIError hk D P Q r n ≤ 1 :=
  measureReal_le_one

private lemma divergenceAcceptSet_mono {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (P : PosPMF k) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (n : ℕ) :
    divergenceAcceptSet hk D P r₁ n ⊆ divergenceAcceptSet hk D P r₂ n :=
  fun _ hz ↦ lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal hr)

/-- Type-I error probability is antitone in the threshold `r`. -/
theorem antitone_divergenceTypeIError {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (P : PosPMF k) (n : ℕ) : Antitone (fun r ↦ divergenceTypeIError hk D P r n) :=
  fun _ _ hr ↦ measureReal_mono (compl_subset_compl.mpr (divergenceAcceptSet_mono hk D P hr n))

/-- Type-II error probability is monotone in the threshold `r`. -/
theorem monotone_divergenceTypeIIError {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (P Q : PosPMF k) (n : ℕ) : Monotone (fun r ↦ divergenceTypeIIError hk D P Q r n) :=
  fun _ _ hr ↦ measureReal_mono (divergenceAcceptSet_mono hk D P hr n)

/-- Rejection-region expression for the Type-I error probability:
$\alpha_n(\mathcal{C}_n^D(r)) = P^n(\{ z^n : r \le D(\tilde{P}_{z^n} \Vert P) \})$. -/
theorem divergenceTypeIError_eq_measureReal_ge {k : ℕ} (hk : 2 ≤ k)
    (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k) (r : ℝ) (n : ℕ) :
    divergenceTypeIError hk D P r n =
      (Measure.pi fun _ : Fin n ↦ P.toPMF.toMeasure).real
        { z | ENNReal.ofReal r ≤ divergenceExt hk D (empiricalPMF (by omega) n z) P } := by
  rw [divergenceTypeIError_def]
  congr 1; ext z; simp [not_lt]

/-- Type-class decomposition of the Type-II error probability for thresholds `r ≤ r_bdry` below
the boundary separation level of `D` (`part1proof.tex`, `\eqref{eq:tyerr}`). -/
theorem divergenceTypeIIError_eq_sum_pmfTypeClass {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P Q : PosPMF k)
    {r_bdry r : ℝ}
    (h_bdry : ∀ T : PMF (Fin k), (∃ i : Fin k, T i = 0) →
      ENNReal.ofReal r_bdry ≤ divergenceExt hk D T P)
    (hr : r ≤ r_bdry) (n : ℕ) :
    divergenceTypeIIError hk D P Q r n =
      ∑ P_tilde ∈ ((finite_empiricalTypeSet (by omega) n).inter_of_left
          { T | ∃ P' : PosPMF k, P'.toPMF = T ∧ D P' P < r }).toFinset,
        (Measure.pi fun _ : Fin n ↦ Q.toPMF.toMeasure).real
          (pmfTypeClass (by omega) n P_tilde) := by
  have hsub : divergenceAcceptSet hk D P r n =
      { z : Fin n → Fin k | empiricalPMF (by omega) n z ∈
          { T : PMF (Fin k) | ∃ P' : PosPMF k, P'.toPMF = T ∧ D P' P < r } } := by
    rw [← sublevel_divergenceExt_eq_of_le_bdry hD h_bdry hr]; rfl
  rw [divergenceTypeIIError_def, hsub]
  exact measureReal_pi_mem_eq_sum_inter_pmfTypeClass (by omega) Q.toPMF n _

end DivergenceTestErrors

/-! ### 2. Null spectral eigenvalues of $\bm{\Sigma}_{\mathbf{P}}^{-1/2} \bm{A}_{D,\mathbf{P}}
\bm{\Sigma}_{\mathbf{P}}^{-1/2}$ -/

section NullSpectrum

/-- Spectral eigenvalue vector $\bm{\lambda} = (\lambda_1, \ldots, \lambda_{k-1})^{\mathsf{T}}$ of
the positive-definite matrix $\bm{\Sigma}_{\mathbf{P}}^{-1/2} \bm{A}_{D,\mathbf{P}}
\bm{\Sigma}_{\mathbf{P}}^{-1/2}$ (`results.tex:16-17`, `apdxA_divcon.tex:65-75`). -/
def nullDivSpectrum {k : ℕ} (hk : 2 ≤ k) {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (P : PosPMF k) : Fin (k - 1) → ℝ :=
  (Matrix.isHermitian_sqrt_mul_mul_sqrt (simplexCovMatrix hk P)
    (isHermitian_divergenceMatrix hD P)).eigenvalues

/-- Definitional expansion of `nullDivSpectrum`. -/
theorem nullDivSpectrum_def {k : ℕ} (hk : 2 ≤ k) {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (P : PosPMF k) :
    nullDivSpectrum hk hD P =
      (Matrix.isHermitian_sqrt_mul_mul_sqrt (simplexCovMatrix hk P)
        (isHermitian_divergenceMatrix hD P)).eigenvalues := by
  rw [nullDivSpectrum]

private lemma posDef_sqrt_mul_mul_sqrt {d : ℕ}
    {S Θ : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hΘ : Θ.PosDef) :
    (CFC.sqrt S * Θ * CFC.sqrt S).PosDef := by
  have hsqrt_herm : (CFC.sqrt S).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hsqrt_sq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  set R := CFC.sqrt S
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ.isHermitian) fun x hx ↦ ?_
  have hR_ne : R *ᵥ x ≠ 0 := by
    intro hzero
    have hSx : S *ᵥ x = 0 := by
      rw [← hsqrt_sq, ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
    have hpos := hS.dotProduct_mulVec_pos hx
    rw [hSx, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hquad : star x ⬝ᵥ ((R * Θ * R) *ᵥ x) = star (R *ᵥ x) ⬝ᵥ (Θ *ᵥ (R *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, hsqrt_herm.eq, Matrix.mulVec_mulVec]
  rw [hquad]
  exact hΘ.dotProduct_mulVec_pos hR_ne

/-- Every spectral weight $\lambda_i$ in `nullDivSpectrum hk hD P` is strictly positive. -/
theorem nullDivSpectrum_pos {k : ℕ} (hk : 2 ≤ k) {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (P : PosPMF k) (i : Fin (k - 1)) :
    0 < nullDivSpectrum hk hD P i := by
  rw [nullDivSpectrum_def]
  exact (posDef_sqrt_mul_mul_sqrt (posDef_simplexCovMatrix hk P)
    (posDef_divergenceMatrix hD P)).eigenvalues_pos i

private lemma sqrt_simplexCovMatrix_mul_fisher_mul_sqrt {k : ℕ} (hk : 2 ≤ k) (P : PosPMF k) :
    CFC.sqrt (simplexCovMatrix hk P) * simplexFisherMatrix hk P *
      CFC.sqrt (simplexCovMatrix hk P) = 1 := by
  let S := simplexCovMatrix hk P
  have hS : S.PosDef := posDef_simplexCovMatrix hk P
  have hsqrt_sq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hdet_ne : (CFC.sqrt S).det ≠ 0 := by
    intro h0
    have hdetS : S.det = 0 := by rw [← hsqrt_sq, Matrix.det_mul, h0, zero_mul]
    exact hS.det_pos.ne' hdetS
  have hunit : IsUnit (CFC.sqrt S) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_ne)
  refine hunit.mul_left_cancel ?_
  calc CFC.sqrt S * (CFC.sqrt S * simplexFisherMatrix hk P * CFC.sqrt S)
      = (CFC.sqrt S * CFC.sqrt S) * simplexFisherMatrix hk P * CFC.sqrt S := by
        simp only [Matrix.mul_assoc]
    _ = S * simplexFisherMatrix hk P * CFC.sqrt S := by rw [hsqrt_sq]
    _ = 1 * CFC.sqrt S := by rw [simplexCovMatrix_mul_simplexFisherMatrix hk P]
    _ = CFC.sqrt S * 1 := by rw [Matrix.one_mul, Matrix.mul_one]

/-- When $\bm{A}_{D,\mathbf{P}} = \eta \bm{\Sigma}_{\mathbf{P}}$ for $\eta > 0$ (in particular
for any invariant divergence), all null eigenvalues equal $\eta$:
$\bm{\lambda} = (\eta, \ldots, \eta)^{\mathsf{T}}$ (`results.tex:83`). -/
theorem nullDivSpectrum_eq_const_of_matrix_eq {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k)
    {η : ℝ} (hmat : divergenceMatrix hk D P = η • simplexFisherMatrix hk P) :
    nullDivSpectrum hk hD P = fun _ ↦ η := by
  have hsand : CFC.sqrt (simplexCovMatrix hk P) * divergenceMatrix hk D P *
      CFC.sqrt (simplexCovMatrix hk P) = Matrix.diagonal (fun _ : Fin (k - 1) ↦ η) := by
    rw [hmat, Matrix.mul_smul, Matrix.smul_mul, sqrt_simplexCovMatrix_mul_fisher_mul_sqrt hk P,
      Matrix.smul_one_eq_diagonal]
  have hherm_diag : (Matrix.diagonal (fun _ : Fin (k - 1) ↦ η)).IsHermitian :=
    Matrix.isHermitian_diagonal _
  have heig : (Matrix.isHermitian_sqrt_mul_mul_sqrt (simplexCovMatrix hk P)
      (isHermitian_divergenceMatrix hD P)).eigenvalues = hherm_diag.eigenvalues := by
    congr 1
  ext i
  rw [nullDivSpectrum_def, heig, Matrix.IsHermitian.eigenvalues_eq]
  have hvec : (Matrix.diagonal (fun _ : Fin (k - 1) ↦ η)) *ᵥ
      ⇑(hherm_diag.eigenvectorBasis i) = η • ⇑(hherm_diag.eigenvectorBasis i) := by
    ext j; simp [Matrix.mulVec_diagonal]
  have horth : star ⇑(hherm_diag.eigenvectorBasis i) ⬝ᵥ
      ⇑(hherm_diag.eigenvectorBasis i) = 1 := by
    have hnorm : ‖hherm_diag.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hherm_diag.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simp only [sq, Real.norm_eq_abs, abs_mul_abs_self, dotProduct, Pi.star_apply, star_trivial]
      at hnorm ⊢
    exact hnorm
  rw [hvec, dotProduct_smul, horth, smul_eq_mul, mul_one, RCLike.re_to_real]

/-- Equal-eigenvalue specialization of the null generalized chi-square tail function: when
$\bm{A}_{D,\mathbf{P}} = \eta \bm{\Sigma}_{\mathbf{P}}$ with $\eta > 0$,
$\mathsf{Q}_{\chi^2_{\bm{\lambda}, k-1}}(c) = \mathsf{Q}_{\chi^2_{k-1}}(c / \eta)$
(`results.tex:85`). -/
theorem genChiSqTail_nullDivSpectrum_of_matrix_eq {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k)
    {η : ℝ} (hη : 0 < η) (hmat : divergenceMatrix hk D P = η • simplexFisherMatrix hk P)
    (c : ℝ) :
    genChiSqTail (nullDivSpectrum hk hD P) c = chiSqTail (k - 1) (c / η) := by
  rw [nullDivSpectrum_eq_const_of_matrix_eq hk hD P hmat, genChiSqTail_const hη c]

end NullSpectrum

/-! ### 3. Asymptotic generalized chi-square null convergence (`Lemma \ref{convgdiv}`) -/

section NullAsymptotics

/-- Scaled divergence test statistic $n D(\tilde{P}_{z^n} \Vert P)$ on `Fin n → Fin k`. -/
def scaledDivStat {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k)
    (n : ℕ) (z : Fin n → Fin k) : ℝ :=
  (n : ℝ) * (divergenceExt hk D (empiricalPMF (by omega) n z) P).toReal

/-- Definitional expansion of `scaledDivStat`. -/
theorem scaledDivStat_def {k : ℕ} (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k)
    (n : ℕ) (z : Fin n → Fin k) :
    scaledDivStat hk D P n z =
      (n : ℝ) * (divergenceExt hk D (empiricalPMF (by omega) n z) P).toReal := by
  rw [scaledDivStat]

private lemma pmfCoordVec_toPMF_eq_posPMFCoord {k : ℕ} (P : PosPMF k) :
    pmfCoordVec P.toPMF = posPMFCoord P := by
  ext i; simp [pmfCoordVec_apply, posPMFCoord_apply, PosPMF.real_def]

private lemma quadForm_eq_double_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, A.toEuclideanLin v⟫ = ∑ ℓ : Fin d, ∑ m : Fin d, A ℓ m * v ℓ * v m := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma scaledDivStat_eq_mul_coordDivergence_of_forall_ne_zero {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k)
    (n : ℕ) {z : Fin n → Fin k} (hz : ∀ i : Fin k, empiricalPMF (by omega) n z i ≠ 0) :
    scaledDivStat hk D P n z =
      (n : ℝ) * coordDivergence hk D (empiricalCoordVec hk n z) (posPMFCoord P) := by
  let T : PosPMF k := PosPMF.mk (empiricalPMF (by omega) n z) hz
  have hcoord : empiricalCoordVec hk n z = posPMFCoord T := by
    ext i; simp [T, posPMFCoord_apply, PosPMF.real_def]
  rw [scaledDivStat_def, hcoord, coordDivergence_posPMFCoord hk D T P]
  change (n : ℝ) * (divergenceExt hk D T.toPMF P).toReal = (n : ℝ) * D T P
  rw [divergenceExt_posPMF hD T P, ENNReal.toReal_ofReal (hD.nonneg T P)]

/-- **Quadratic Taylor approximation of the scaled divergence statistic (`\eqref{eq:divstat}`)**:
under $Z^n \sim P^n$,
$n D(\tilde{P}_{Z^n} \Vert P) - (\mathbf{V}_n^{k-1})^{\mathsf{T}} \bm{A}_{D,\mathbf{P}}
\mathbf{V}_n^{k-1} = o_P(1)$ where $\mathbf{V}_n^{k-1} = \sqrt{n}(\tilde{\mathbf{P}}_{Z^n} -
\mathbf{P})$. -/
theorem isLittleOInProb_scaledDivStat_sub_quadForm {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k) :
    IsLittleOInProb
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P.toPMF.toMeasure)
      (fun n (z : Fin n → Fin k) ↦
        scaledDivStat hk D P n z -
          ⟪√(n : ℝ) • (empiricalCoordVec hk n z - posPMFCoord P),
            (divergenceMatrix hk D P).toEuclideanLin
              (√(n : ℝ) • (empiricalCoordVec hk n z - posPMFCoord P))⟫)
      (fun _ ↦ 1) := by
  let Pn : (n : ℕ) → Measure (Fin n → Fin k) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ P.toPMF.toMeasure
  let a : EuclideanSpace ℝ (Fin (k - 1)) := posPMFCoord P
  let g : EuclideanSpace ℝ (Fin (k - 1)) → ℝ := fun y ↦ coordDivergence hk D y a
  let r : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 1 / √(n : ℝ)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    dsimp [r]; split_ifs with hn; · exact zero_lt_one
    · exact one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ 1 / √(n : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [r]; simp [show n ≠ 0 by omega]
  have hX : IsBigOInProb Pn (fun n z ↦ empiricalCoordVec hk n z - a) r := by
    simpa only [Pn, a, pmfCoordVec_toPMF_eq_posPMFCoord] using
      isBigOInProb_empiricalCoordVec_sub_posRate hk P.toPMF
  have htay : IsLittleOInProb Pn
      (fun n z ↦ g (empiricalCoordVec hk n z) -
        (g a + ∑ ℓ : Fin (k - 1), fderiv ℝ g a (EuclideanSpace.single ℓ 1) *
            (empiricalCoordVec hk n z ℓ - a ℓ) +
          (1 / 2 : ℝ) * ∑ ℓ : Fin (k - 1), ∑ m : Fin (k - 1),
            fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single m 1)) a
              (EuclideanSpace.single ℓ 1) *
              (empiricalCoordVec hk n z ℓ - a ℓ) * (empiricalCoordVec hk n z m - a m)))
      (fun n ↦ (r n) ^ 2) :=
    stochastic_taylor_two hr_pos hr_zero hX (isOpen_simplexChartDomain k)
      (posPMFCoord_mem_simplexChartDomain hk P) ((hD.contDiffOn_left P).of_le (by simp))
  have hga : g a = 0 := by
    dsimp [g, a]; rw [coordDivergence_posPMFCoord hk D P P, hD.self P]
  have hfderiv_a : fderiv ℝ g a = 0 := fderiv_coordDivergence_self_eq_zero hD P
  have hsnd_a (ℓ m : Fin (k - 1)) :
      fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single m 1)) a (EuclideanSpace.single ℓ 1) =
        2 * divergenceMatrix hk D P ℓ m := by
    rw [divergenceMatrix_apply hk D P ℓ m]; ring
  have htay_quad : IsLittleOInProb Pn
      (fun n z ↦ g (empiricalCoordVec hk n z) -
        ⟪empiricalCoordVec hk n z - a,
          (divergenceMatrix hk D P).toEuclideanLin (empiricalCoordVec hk n z - a)⟫)
      (fun n ↦ (r n) ^ 2) := by
    refine htay.congr_eventually (Eventually.of_forall fun n ↦ ⟨fun z ↦ ?_, rfl⟩)
    simp only [hga, hfderiv_a, zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, hsnd_a, quadForm_eq_double_sum, PiLp.sub_apply]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hscaled_g : IsLittleOInProb Pn
      (fun n z ↦ (n : ℝ) * g (empiricalCoordVec hk n z) -
        ⟪√(n : ℝ) • (empiricalCoordVec hk n z - a),
          (divergenceMatrix hk D P).toEuclideanLin
            (√(n : ℝ) • (empiricalCoordVec hk n z - a))⟫)
      (fun _ ↦ 1) := by
    refine (htay_quad.inv_smul_one
      (Eventually.of_forall fun _ ↦ sq_pos_of_pos (hr_pos _))).congr_eventually ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : n ≠ 0 := by omega
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hinv : ((r n) ^ 2)⁻¹ = (n : ℝ) := by
      dsimp [r]; simp [hn_ne, Real.sq_sqrt hn_nonneg]
    refine ⟨fun z ↦ ?_, rfl⟩
    simp only [smul_eq_mul, hinv, mul_sub, map_smul, real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc, Real.mul_self_sqrt hn_nonneg]
  have hbdry_diff : IsLittleOInProb Pn
      (fun n z ↦ scaledDivStat hk D P n z - (n : ℝ) * g (empiricalCoordVec hk n z))
      (fun _ ↦ 1) := by
    rw [isLittleOInProb_def]; intro ε hε
    have hsub (n : ℕ) :
        { z : Fin n → Fin k |
            ε < ‖scaledDivStat hk D P n z - (n : ℝ) * g (empiricalCoordVec hk n z)‖ / 1 } ⊆
          { z : Fin n → Fin k | ∃ i : Fin k, empiricalPMF (by omega) n z i = 0 } := by
      intro z hz
      simp only [Set.mem_ofPred_eq, div_one, Real.norm_eq_abs] at hz
      by_contra hno_zero
      have hall_ne : ∀ i : Fin k, empiricalPMF (by omega) n z i ≠ 0 :=
        fun i hi ↦ hno_zero ⟨i, hi⟩
      rw [scaledDivStat_eq_mul_coordDivergence_of_forall_ne_zero hk hD P n hall_ne, sub_self,
        abs_zero] at hz
      linarith
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (hsub n))
      (tendsto_measureReal_pi_exists_empiricalPMF_eq_zero (by omega) P.apply_ne_zero)
  refine (hbdry_diff.add hscaled_g).congr_eventually
    (Eventually.of_forall fun n ↦ ⟨fun z ↦ ?_, rfl⟩)
  dsimp only [a]; ring

/-- **Convergence in distribution of $n D(\tilde{P}_{Z^n} \Vert P)$ (`apdxA_divcon.tex:82-86`)**:
under $Z^n \sim P^n$, the scaled divergence statistic `scaledDivStat hk D P n z` converges in
distribution to `genChiSquaredUnitMeasure (nullDivSpectrum hk hD P)`. -/
theorem tendstoInDistribution_scaledDivStat {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k) :
    TendstoInDistribution
      (scaledDivStat hk D P)
      atTop id
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P.toPMF.toMeasure)
      (genChiSquaredUnitMeasure (nullDivSpectrum hk hD P)) := by
  let Pn : (n : ℕ) → Measure (Fin n → Fin k) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ P.toPMF.toMeasure
  let V : (n : ℕ) → (Fin n → Fin k) → EuclideanSpace ℝ (Fin (k - 1)) :=
    fun n z ↦ √(n : ℝ) • (empiricalCoordVec hk n z - posPMFCoord P)
  let q : EuclideanSpace ℝ (Fin (k - 1)) → ℝ :=
    fun v ↦ ⟪v, (divergenceMatrix hk D P).toEuclideanLin v⟫
  have hcov_eq : categoricalCovMatrix P.toPMF = simplexCovMatrix hk P := by
    ext i j; simp [categoricalCovMatrix_apply, simplexCovMatrix_apply, PosPMF.real_def]
  have hV_clt : TendstoInDistribution V atTop id Pn
      (multivariateGaussian 0 (simplexCovMatrix hk P)) := by
    simpa only [V, Pn, pmfCoordVec_toPMF_eq_posPMFCoord, hcov_eq] using
      tendstoInDistribution_sqrt_smul_empiricalCoordVec_sub hk P.toPMF
  have hq_cont : Continuous q := Continuous.inner continuous_id
    (divergenceMatrix hk D P).toEuclideanLin.continuous_of_finiteDimensional
  have hqV_raw : TendstoInDistribution (fun n z ↦ q (V n z)) atTop q Pn
      (multivariateGaussian 0 (simplexCovMatrix hk P)) :=
    hV_clt.continuous_comp (g := q) hq_cont
  have hmap_q : (multivariateGaussian 0 (simplexCovMatrix hk P)).map q =
      genChiSquaredUnitMeasure (nullDivSpectrum hk hD P) := by
    rw [nullDivSpectrum_def]
    exact map_inner_toEuclideanLin_multivariateGaussian_zero (simplexCovMatrix hk P)
      (isHermitian_divergenceMatrix hD P)
  have hqV : TendstoInDistribution (fun n z ↦ q (V n z)) atTop id Pn
      (genChiSquaredUnitMeasure (nullDivSpectrum hk hD P)) := by
    refine ⟨hqV_raw.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hpm_eq : (⟨(multivariateGaussian 0 (simplexCovMatrix hk P)).map q, inferInstance⟩ :
        ProbabilityMeasure ℝ) =
        ⟨(genChiSquaredUnitMeasure (nullDivSpectrum hk hD P)).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hmap_q.trans Measure.map_id.symm)
    exact hpm_eq ▸ hqV_raw.tendsto
  exact tendstoInDistribution_of_isLittleOInProb_sub hqV
    (fun n ↦ (measurable_of_countable (scaledDivStat hk D P n)).aemeasurable)
    (isLittleOInProb_scaledDivStat_sub_quadForm hk hD P)

private lemma measureReal_lt_eq_one_sub_tailProb_of_noAtoms {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (c : ℝ) :
    |P.real { ω | X ω < c } - (1 - tailProb μ c)| ≤
      sSup (Set.range fun x : ℝ ↦ |P.real { ω | X ω ≤ x } - μ.real { u | u ≤ x }|) := by
  let K : ℝ := sSup (Set.range fun x : ℝ ↦ |P.real { ω | X ω ≤ x } - μ.real { u | u ≤ x }|)
  have hbdd := bddAbove_range_abs_measureReal_le_sub P μ X id
  let x : ℕ → ℝ := fun m ↦ c - 1 / ((m : ℝ) + 1)
  have hx_lt (m : ℕ) : x m < c := by
    dsimp [x]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  have hx_mono : Monotone x := fun a b hab ↦ by
    dsimp [x]
    have hle : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    linarith
  have hx_lim : Tendsto x atTop (𝓝 c) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := c)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have h_union_X : { ω | X ω < c } = ⋃ m : ℕ, { ω | X ω ≤ x m } := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun ha ↦ ?_, fun ⟨m, hm⟩ ↦ hm.trans_lt (hx_lt m)⟩
    obtain ⟨m, hm⟩ := (hx_lim.eventually (Ioi_mem_nhds ha)).exists
    exact ⟨m, hm.le⟩
  have h_union_id : { u : ℝ | u < c } = ⋃ m : ℕ, { u : ℝ | u ≤ x m } := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun ha ↦ ?_, fun ⟨m, hm⟩ ↦ hm.trans_lt (hx_lt m)⟩
    obtain ⟨m, hm⟩ := (hx_lim.eventually (Ioi_mem_nhds ha)).exists
    exact ⟨m, hm.le⟩
  have hlim_P : Tendsto (fun m : ℕ ↦ P.real { ω | X ω ≤ x m }) atTop
      (𝓝 (P.real { ω | X ω < c })) := by
    rw [h_union_X]
    have hmono_set : Monotone (fun m : ℕ ↦ { ω | X ω ≤ x m }) :=
      fun a b hab _ hω ↦ le_trans hω (hx_mono hab)
    simpa only [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
        (tendsto_measure_iUnion_atTop hmono_set)
  have hlim_μ : Tendsto (fun m : ℕ ↦ μ.real { u : ℝ | u ≤ x m }) atTop
      (𝓝 (1 - tailProb μ c)) := by
    have hlt_eq : μ.real { u : ℝ | u < c } = 1 - tailProb μ c := by
      have hdisj : Disjoint { u : ℝ | u < c } (Ici c) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1
      have huniv : { u : ℝ | u < c } ∪ Ici c = univ := by
        ext u; simp [lt_or_ge]
      have hsum : μ.real { u : ℝ | u < c } + tailProb μ c = 1 := by
        rw [tailProb_def, ← measureReal_union hdisj measurableSet_Ici, huniv, probReal_univ]
      linarith
    rw [← hlt_eq, h_union_id]
    have hmono_set : Monotone (fun m : ℕ ↦ { u : ℝ | u ≤ x m }) :=
      fun a b hab _ hu ↦ le_trans hu (hx_mono hab)
    simpa only [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
        (tendsto_measure_iUnion_atTop hmono_set)
  have hterm_le (m : ℕ) : |P.real { ω | X ω ≤ x m } - μ.real { u : ℝ | u ≤ x m }| ≤ K :=
    le_csSup hbdd ⟨x m, rfl⟩
  exact le_of_tendsto ((hlim_P.sub hlim_μ).abs) (Eventually.of_forall hterm_le)

/-- **Uniform Pólya tail convergence (`Lemma \ref{convgdiv}`, `\eqref{eq:betdiv}`)**: for any
simplex divergence `D` (`2 ≤ k`) and null distribution `P : PosPMF k`, there exist `M₀ > 0`,
`N₀ : ℕ`, and a sequence `δ : ℕ → ℝ` with `0 < δ n` and `δ n → 0` (independent of `c`) such that
for all `n ≥ N₀` and all `c > 0`,
$|\alpha_n(\mathcal{C}_n^D(c/n)) - \mathsf{Q}_{\chi^2_{\bm{\lambda}, k-1}}(c)| \le M_0 \delta_n$. -/
theorem exists_uniform_nullDivTail_bound {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k) :
    ∃ M₀ > 0, ∃ N₀ : ℕ, ∃ δ : ℕ → ℝ,
      (∀ n : ℕ, 0 < δ n) ∧ Filter.Tendsto δ Filter.atTop (𝓝 0) ∧
      ∀ n ≥ N₀, ∀ c : ℝ, 0 < c →
        |divergenceTypeIError hk D P (c / (n : ℝ)) n -
          genChiSqTail (nullDivSpectrum hk hD P) c| ≤ M₀ * δ n := by
  let Pn : (n : ℕ) → Measure (Fin n → Fin k) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ P.toPMF.toMeasure
  let μ : Measure ℝ := genChiSquaredUnitMeasure (nullDivSpectrum hk hD P)
  have _ : NullSingletonClass μ :=
    nullSingletonClass_genChiSquaredUnitMeasure (by omega) (nullDivSpectrum_pos hk hD P)
  have _ : NullSingletonClass (μ.map id) := by
    rw [Measure.map_id]; exact ‹NullSingletonClass μ›
  let K : ℕ → ℝ := fun n ↦ sSup (Set.range fun x : ℝ ↦
    |(Pn n).real { z | scaledDivStat hk D P n z ≤ x } - μ.real { u | u ≤ x }|)
  let B : (n : ℕ) → Set (Fin n → Fin k) :=
    fun n ↦ { z | ∃ i : Fin k, empiricalPMF (by omega) n z i = 0 }
  have hK_lim : Tendsto K atTop (𝓝 0) :=
    (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
      (fun n ↦ (measurable_of_countable (scaledDivStat hk D P n)).aemeasurable)
      aemeasurable_id).mp (tendstoInDistribution_scaledDivStat hk hD P)
  have hB_lim : Tendsto (fun n : ℕ ↦ (Pn n).real (B n)) atTop (𝓝 0) :=
    tendsto_measureReal_pi_exists_empiricalPMF_eq_zero (by omega) P.apply_ne_zero
  let δ : ℕ → ℝ := fun n ↦ K n + (Pn n).real (B n) + 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by
    have hK_nonneg : 0 ≤ K n :=
      (abs_nonneg _).trans (le_csSup (bddAbove_range_abs_measureReal_le_sub (Pn n) μ _ id) ⟨0, rfl⟩)
    have hB_nonneg : 0 ≤ (Pn n).real (B n) := measureReal_nonneg
    have h1_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    dsimp [δ]; linarith
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa only [add_zero] using (hK_lim.add hB_lim).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨1, zero_lt_one, 1, δ, hδ_pos, hδ_lim, fun n hn c hc ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.one_pos.trans_le hn)
  let A_rej : Set (Fin n → Fin k) :=
    { z | ENNReal.ofReal (c / (n : ℝ)) ≤ divergenceExt hk D (empiricalPMF (by omega) n z) P }
  let A_stat : Set (Fin n → Fin k) := { z | c ≤ scaledDivStat hk D P n z }
  have h_bdry_diff : |(Pn n).real A_rej - (Pn n).real A_stat| ≤ (Pn n).real (B n) := by
    have h_eq_on_compl : ∀ z ∉ B n, (z ∈ A_rej ↔ z ∈ A_stat) := fun z hz ↦ by
      have hall_ne : ∀ i : Fin k, empiricalPMF (by omega) n z i ≠ 0 :=
        fun i hi ↦ hz ⟨i, hi⟩
      let T : PosPMF k := PosPMF.mk (empiricalPMF (by omega) n z) hall_ne
      have hcoord : empiricalCoordVec hk n z = posPMFCoord T := by
        ext i; simp [T, posPMFCoord_apply, PosPMF.real_def]
      simp only [A_rej, A_stat, Set.mem_ofPred_eq]
      rw [scaledDivStat_eq_mul_coordDivergence_of_forall_ne_zero hk hD P n hall_ne, hcoord,
        coordDivergence_posPMFCoord hk D T P]
      change ENNReal.ofReal (c / (n : ℝ)) ≤ divergenceExt hk D T.toPMF P ↔ c ≤ (n : ℝ) * D T P
      rw [divergenceExt_posPMF hD T P, ENNReal.ofReal_le_ofReal_iff (hD.nonneg T P),
        div_le_iff₀' hn_pos]
    have h1 : A_rej ⊆ A_stat ∪ B n := fun z hz ↦
      by_cases (fun hB : z ∈ B n ↦ Or.inr hB) fun hB ↦ Or.inl ((h_eq_on_compl z hB).mp hz)
    have h2 : A_stat ⊆ A_rej ∪ B n := fun z hz ↦
      by_cases (fun hB : z ∈ B n ↦ Or.inr hB) fun hB ↦ Or.inl ((h_eq_on_compl z hB).mpr hz)
    have hm1 : (Pn n).real A_rej ≤ (Pn n).real A_stat + (Pn n).real (B n) :=
      (measureReal_mono h1).trans (measureReal_union_le _ _)
    have hm2 : (Pn n).real A_stat ≤ (Pn n).real A_rej + (Pn n).real (B n) :=
      (measureReal_mono h2).trans (measureReal_union_le _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h_stat_tail : |(Pn n).real A_stat - genChiSqTail (nullDivSpectrum hk hD P) c| ≤ K n := by
    have hcompl : (Pn n).real A_stat = 1 - (Pn n).real { z | scaledDivStat hk D P n z < c } := by
      have hdisj : Disjoint { z | scaledDivStat hk D P n z < c } A_stat :=
        Set.disjoint_left.mpr fun z h1 h2 ↦
          not_lt_of_ge (show c ≤ scaledDivStat hk D P n z from h2)
            (show scaledDivStat hk D P n z < c from h1)
      have huniv : { z | scaledDivStat hk D P n z < c } ∪ A_stat = univ := by
        ext z; simp [A_stat, lt_or_ge]
      have hsum : (Pn n).real { z | scaledDivStat hk D P n z < c } + (Pn n).real A_stat = 1 := by
        rw [← measureReal_union hdisj .of_discrete, huniv, probReal_univ]
      linarith
    rw [hcompl, genChiSqTail_def,
      show 1 - (Pn n).real { z | scaledDivStat hk D P n z < c } - tailProb μ c =
        -((Pn n).real { z | scaledDivStat hk D P n z < c } - (1 - tailProb μ c)) by ring,
      abs_neg]
    exact measureReal_lt_eq_one_sub_tailProb_of_noAtoms (scaledDivStat hk D P n) c
  rw [one_mul, divergenceTypeIError_eq_measureReal_ge]
  change |(Pn n).real A_rej - genChiSqTail (nullDivSpectrum hk hD P) c| ≤ δ n
  have htri := abs_sub_le ((Pn n).real A_rej) ((Pn n).real A_stat)
    (genChiSqTail (nullDivSpectrum hk hD P) c)
  have h1_nonneg : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  dsimp [δ]; linarith

end NullAsymptotics

end Papers.arxiv_2403_03537
end
