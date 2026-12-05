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

public import Papers.arxiv_2403_03537.AsymptoticNull
public import Papers.arxiv_2403_03537.Examples
public import Papers.arxiv_2403_03537.QuantileBounds

/-!
# Second-Order Term Ratio and Bidirectional Superiority of Divergence Tests

Formalizes the second-order term ratio $\rho(P, Q, \epsilon)$ comparing a general divergence test
$\mathcal{C}_n^D(r)$ against the Hoeffding test $\mathcal{C}_n^{D_{\mathrm{KL}}}(r)$, proves
$\rho(P, Q, \epsilon) = 1$ for invariant divergences, establishes bidirectional strict
superiority ($\exists Q_1, \rho(P, Q_1, \epsilon) < 1$ and
$\exists Q_2, \rho(P, Q_2, \epsilon) > 1$) whenever the null spectrum $\bm{\lambda}$ is
non-constant, and instantiates the result on the concrete $k = 3$ squared Mahalanobis test at
$P_0 = (0.15, 0.6, 0.25)$ and $\epsilon_0 = 0.02$ (`Simulations.tex`, `arXiv:2403.03537`).

## Main declarations

* `Papers.«arxiv-2403.03537».secondOrderRatio`, `secondOrderRatio_def`, `secondOrderRatio_pos`,
  `secondOrderRatio_lt_one_iff`, `one_lt_secondOrderRatio_iff`.
* `Papers.«arxiv-2403.03537».secondOrderRatio_eq_one_of_matrix_eq`,
  `secondOrderRatio_eq_one_of_isInvariantDivergence`.
* `Papers.«arxiv-2403.03537».exists_secondOrderRatio_lt_one_and_one_lt`.
* `Papers.«arxiv-2403.03537».simNullDistP1`, `simNullDistP1_def`,
  `exists_simMahalanobis_bidirectional_witness`.

## Source correspondence

* `Simulations.tex`: `\eqref{eq:so1}`–`\eqref{eq:ratiodh}` (lines 13–23).
* `Simulations.tex`: Section IV-A–IV-C bidirectional superiority observations (lines 65, 86, 152).
* `Simulations.tex`: `Fig. \ref{fig:is_p1}` null hypothesis $P = (0.15, 0.6, 0.25)$ and level
  $\epsilon = 0.02$ (lines 30–32).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_03537

/-! ### 1. Second-order term ratio $\rho(P, Q, \epsilon)$ and invariant collapse -/

section SecondOrderRatio

/-- Second-order term ratio `\eqref{eq:ratiodh}` comparing a simplex divergence test
$\mathcal{C}_n^D(r)$ to the Hoeffding test $\mathcal{C}_n^{D_{\mathrm{KL}}}(r)$:
$$\rho(P, Q, \epsilon) =
  \frac{\sqrt{\mathbf{c}^{\mathsf{T}} \bm{A}_{D,\mathbf{P}}^{-1} \mathbf{c}}\,
        \sqrt{\mathsf{Q}^{-1}_{\chi^2_{\bm{\lambda}, k-1}}(\epsilon)}}
       {\sqrt{V_{\mathrm{KL}}(P \Vert Q)}\,
        \sqrt{\mathsf{Q}^{-1}_{\chi^2_{k-1}}(\epsilon)}}.$$ -/
def secondOrderRatio {k : ℕ} (hk : 2 ≤ k) {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (P Q : PosPMF k) (ε : ℝ) : ℝ :=
  (√⟪logRatioCoord hk P Q, (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ *
      √(genChiSqInvTail (nullDivSpectrum hk hD P) ε)) /
    (√(klVariance P Q) * √(chiSqInvTail (k - 1) ε))

/-- Definitional expansion of `secondOrderRatio`. -/
theorem secondOrderRatio_def {k : ℕ} (hk : 2 ≤ k) {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (P Q : PosPMF k) (ε : ℝ) :
    secondOrderRatio hk hD P Q ε =
      (√⟪logRatioCoord hk P Q, (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ *
          √(genChiSqInvTail (nullDivSpectrum hk hD P) ε)) /
        (√(klVariance P Q) * √(chiSqInvTail (k - 1) ε)) := by
  rw [secondOrderRatio]

private lemma quadForm_inv_divergenceMatrix_pos {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) {P Q : PosPMF k}
    (hPQ : P ≠ Q) :
    0 < ⟪logRatioCoord hk P Q,
      (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ := by
  have hpd := (posDef_divergenceMatrix hD P).inv
  have hc_ne : (logRatioCoord hk P Q).ofLp ≠ 0 := fun h ↦
    hPQ ((logRatioCoord_eq_zero_iff hk P Q).mp (WithLp.ofLp_injective 2 h))
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, star_trivial, mul_comm] using hpd.dotProduct_mulVec_pos hc_ne

/-- For distinct `P ≠ Q` and interior level `ε ∈ (0, 1)`, `secondOrderRatio hk hD P Q ε > 0`. -/
theorem secondOrderRatio_pos {k : ℕ} (hk : 2 ≤ k) {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) {P Q : PosPMF k} (hPQ : P ≠ Q)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    0 < secondOrderRatio hk hD P Q ε := by
  rw [secondOrderRatio_def]
  have hq : 0 < ⟪logRatioCoord hk P Q,
      (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ :=
    quadForm_inv_divergenceMatrix_pos hk hD hPQ
  have hg : 0 < genChiSqInvTail (nullDivSpectrum hk hD P) ε :=
    genChiSqInvTail_pos (by omega) (nullDivSpectrum_pos hk hD P) hε
  have hv : 0 < klVariance P Q := (klVariance_pos_iff hk P Q).mpr hPQ
  have hc : 0 < chiSqInvTail (k - 1) ε := chiSqInvTail_pos (by omega) hε
  exact div_pos (mul_pos (Real.sqrt_pos.mpr hq) (Real.sqrt_pos.mpr hg))
    (mul_pos (Real.sqrt_pos.mpr hv) (Real.sqrt_pos.mpr hc))

/-- Characterization of $\rho(P, Q, \epsilon) < 1$ (`Simulations.tex`, line 22): the divergence test
has a strictly smaller second-order term magnitude than the Hoeffding test. -/
theorem secondOrderRatio_lt_one_iff {k : ℕ} (hk : 2 ≤ k) {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) {P Q : PosPMF k} (hPQ : P ≠ Q)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    secondOrderRatio hk hD P Q ε < 1 ↔
      √⟪logRatioCoord hk P Q, (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ *
          √(genChiSqInvTail (nullDivSpectrum hk hD P) ε) <
        √(klVariance P Q) * √(chiSqInvTail (k - 1) ε) := by
  rw [secondOrderRatio_def]
  have hden : 0 < √(klVariance P Q) * √(chiSqInvTail (k - 1) ε) :=
    mul_pos (Real.sqrt_pos.mpr ((klVariance_pos_iff hk P Q).mpr hPQ))
      (Real.sqrt_pos.mpr (chiSqInvTail_pos (by omega) hε))
  exact div_lt_one hden

/-- Characterization of $\rho(P, Q, \epsilon) > 1$ (`Simulations.tex`, line 22): the Hoeffding
test has a strictly smaller second-order term magnitude than the divergence test. -/
theorem one_lt_secondOrderRatio_iff {k : ℕ} (hk : 2 ≤ k) {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) {P Q : PosPMF k} (hPQ : P ≠ Q)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    1 < secondOrderRatio hk hD P Q ε ↔
      √(klVariance P Q) * √(chiSqInvTail (k - 1) ε) <
        √⟪logRatioCoord hk P Q, (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ *
          √(genChiSqInvTail (nullDivSpectrum hk hD P) ε) := by
  rw [secondOrderRatio_def]
  have hden : 0 < √(klVariance P Q) * √(chiSqInvTail (k - 1) ε) :=
    mul_pos (Real.sqrt_pos.mpr ((klVariance_pos_iff hk P Q).mpr hPQ))
      (Real.sqrt_pos.mpr (chiSqInvTail_pos (by omega) hε))
  exact one_lt_div hden

/-- When $\bm{A}_{D,\mathbf{P}} = \eta \bm{\Sigma}_{\mathbf{P}}$ for $\eta > 0$, the
second-order term ratio equals `1` identically across all `Q ≠ P` and `ε ∈ (0, 1)`. -/
theorem secondOrderRatio_eq_one_of_matrix_eq {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) {P Q : PosPMF k}
    (hPQ : P ≠ Q) {η : ℝ} (hη : 0 < η)
    (hmat : divergenceMatrix hk D P = η • simplexFisherMatrix hk P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    secondOrderRatio hk hD P Q ε = 1 := by
  have hinv : (divergenceMatrix hk D P)⁻¹ = η⁻¹ • simplexCovMatrix hk P := by
    rw [hmat]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hη.ne', one_smul,
      simplexCovMatrix_mul_simplexFisherMatrix hk P]
  have hq : ⟪logRatioCoord hk P Q,
      (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ =
      η⁻¹ * klVariance P Q := by
    rw [hinv, klVariance_eq_quadForm hk P Q]
    simp [Matrix.toEuclideanLin, real_inner_smul_right]
  have hspec : genChiSqInvTail (nullDivSpectrum hk hD P) ε = η * chiSqInvTail (k - 1) ε := by
    rw [nullDivSpectrum_eq_const_of_matrix_eq hk hD P hmat, genChiSqInvTail_const hη.le hε]
  have hv_nonneg : 0 ≤ klVariance P Q := ((klVariance_pos_iff hk P Q).mpr hPQ).le
  have hc_nonneg : 0 ≤ chiSqInvTail (k - 1) ε := (chiSqInvTail_pos (by omega) hε).le
  have hden_ne : √(klVariance P Q) * √(chiSqInvTail (k - 1) ε) ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr ((klVariance_pos_iff hk P Q).mpr hPQ))
      (Real.sqrt_pos.mpr (chiSqInvTail_pos (by omega) hε))).ne'
  rw [secondOrderRatio_def, hq, hspec, Real.sqrt_mul (inv_nonneg.mpr hη.le),
    Real.sqrt_mul hη.le,
    show √(η⁻¹) * √(klVariance P Q) * (√η * √(chiSqInvTail (k - 1) ε)) =
      (√(η⁻¹) * √η) * (√(klVariance P Q) * √(chiSqInvTail (k - 1) ε)) by ring,
    ← Real.sqrt_mul (inv_nonneg.mpr hη.le), inv_mul_cancel₀ hη.ne', Real.sqrt_one, one_mul]
  exact div_self hden_ne

/-- Every invariant divergence has second-order term ratio `1` relative to the Hoeffding test. -/
theorem secondOrderRatio_eq_one_of_isInvariantDivergence {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hInv : IsInvariantDivergence hk D) {P Q : PosPMF k}
    (hPQ : P ≠ Q) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    secondOrderRatio hk hInv.1 P Q ε = 1 := by
  obtain ⟨hD, η, hη, hmat⟩ := hInv
  exact secondOrderRatio_eq_one_of_matrix_eq hk hD hPQ hη (hmat P) hε

end SecondOrderRatio

/-! ### 2. Bidirectional strict superiority for non-constant null spectra -/

section BidirectionalSuperiority

private lemma inner_toEuclideanLin_symm_cmp {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, M.toEuclideanLin v⟫ = ⟪v, M.toEuclideanLin u⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : M j i = M i j := by simpa using congrFun (congrFun hM i) j
  rw [hij]; ring

private lemma exists_alternative_along_nullEigenvector {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k)
    (i₀ : Fin (k - 1)) :
    ∃ Q : PosPMF k, Q ≠ P ∧ klVariance P Q = 1 ∧
      ⟪logRatioCoord hk P Q, (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ =
        (nullDivSpectrum hk hD P i₀)⁻¹ := by
  let S := simplexCovMatrix hk P
  have hS : S.PosDef := posDef_simplexCovMatrix hk P
  let A := divergenceMatrix hk D P
  have hA : A.PosDef := posDef_divergenceMatrix hD P
  let R := CFC.sqrt S
  have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hR_det : IsUnit R.det := Ne.isUnit fun h0 ↦ by
    have hdetS : S.det = 0 := by rw [← hR_sq, Matrix.det_mul, h0, zero_mul]
    exact hS.det_pos.ne' hdetS
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det
  have hR_inv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_det
  have hR_inv_herm : R⁻¹.IsHermitian := by
    have h1 : R * (R⁻¹)ᴴ = 1 := by
      have h2 := congrArg Matrix.conjTranspose hR_inv_mul
      rwa [Matrix.conjTranspose_mul, hR_herm.eq, Matrix.conjTranspose_one] at h2
    calc (R⁻¹)ᴴ = (R⁻¹ * R) * (R⁻¹)ᴴ := by rw [hR_inv_mul, Matrix.one_mul]
      _ = R⁻¹ * (R * (R⁻¹)ᴴ) := by rw [Matrix.mul_assoc]
      _ = R⁻¹ := by rw [h1, Matrix.mul_one]
  let B := R * A * R
  have hB : B.IsHermitian :=
    Matrix.isHermitian_sqrt_mul_mul_sqrt S (isHermitian_divergenceMatrix hD P)
  have hB_det : IsUnit B.det := by
    dsimp [B]
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hR_det.mul hA.det_pos.ne'.isUnit).mul hR_det
  have hB_inv : B⁻¹ = R⁻¹ * A⁻¹ * R⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc (R⁻¹ * A⁻¹ * R⁻¹) * (R * A * R)
        = R⁻¹ * A⁻¹ * (R⁻¹ * R) * A * R := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (A⁻¹ * A) * R := by simp only [hR_inv_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = R⁻¹ * R := by rw [Matrix.nonsing_inv_mul A hA.det_pos.ne'.isUnit, Matrix.mul_one]
      _ = 1 := hR_inv_mul
  let u : EuclideanSpace ℝ (Fin (k - 1)) := hB.eigenvectorBasis i₀
  have hu_inner : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq u, hB.eigenvectorBasis.orthonormal.1 i₀, one_pow]
  have hw_pos : 0 < nullDivSpectrum hk hD P i₀ := nullDivSpectrum_pos hk hD P i₀
  have hBu : B.toEuclideanLin u = (nullDivSpectrum hk hD P i₀) • u := by
    simp [u, nullDivSpectrum_def, hB.toEuclideanLin_eigenvectorBasis i₀]
  have hBinv_u : B⁻¹.toEuclideanLin u = (nullDivSpectrum hk hD P i₀)⁻¹ • u := by
    have hmul : (nullDivSpectrum hk hD P i₀) • B⁻¹.toEuclideanLin u = u := by
      calc (nullDivSpectrum hk hD P i₀) • B⁻¹.toEuclideanLin u
          = B⁻¹.toEuclideanLin ((nullDivSpectrum hk hD P i₀) • u) :=
              (B⁻¹.toEuclideanLin.map_smul _ _).symm
        _ = B⁻¹.toEuclideanLin (B.toEuclideanLin u) := by rw [hBu]
        _ = (B⁻¹ * B).toEuclideanLin u := by simp [Matrix.toEuclideanLin]
        _ = u := by rw [Matrix.nonsing_inv_mul B hB_det]; simp [Matrix.toEuclideanLin]
    calc B⁻¹.toEuclideanLin u
        = ((nullDivSpectrum hk hD P i₀)⁻¹ * nullDivSpectrum hk hD P i₀) • B⁻¹.toEuclideanLin u := by
            rw [inv_mul_cancel₀ hw_pos.ne', one_smul]
      _ = (nullDivSpectrum hk hD P i₀)⁻¹ • ((nullDivSpectrum hk hD P i₀) • B⁻¹.toEuclideanLin u) :=
            mul_smul _ _ _
      _ = (nullDivSpectrum hk hD P i₀)⁻¹ • u := by rw [hmul]
  let c : EuclideanSpace ℝ (Fin (k - 1)) := R⁻¹.toEuclideanLin u
  have hRc : R.toEuclideanLin c = u := by
    calc R.toEuclideanLin (R⁻¹.toEuclideanLin u)
        = (R * R⁻¹).toEuclideanLin u := by simp [Matrix.toEuclideanLin]
      _ = u := by rw [hR_mul_inv]; simp [Matrix.toEuclideanLin]
  have hc_S : ⟪c, S.toEuclideanLin c⟫ = 1 := by
    have hSc : S.toEuclideanLin c = R.toEuclideanLin (R.toEuclideanLin c) := by
      rw [← hR_sq]; simp [Matrix.toEuclideanLin]
    rw [hSc, ← inner_toEuclideanLin_symm_cmp hR_herm (R.toEuclideanLin c) c, hRc, hu_inner]
  have hc_Ainv : ⟪c, A⁻¹.toEuclideanLin c⟫ = (nullDivSpectrum hk hD P i₀)⁻¹ := by
    calc ⟪c, A⁻¹.toEuclideanLin c⟫
        = ⟪A⁻¹.toEuclideanLin c, R⁻¹.toEuclideanLin u⟫ := real_inner_comm _ _
      _ = ⟪u, R⁻¹.toEuclideanLin (A⁻¹.toEuclideanLin (R⁻¹.toEuclideanLin u))⟫ :=
            inner_toEuclideanLin_symm_cmp hR_inv_herm (A⁻¹.toEuclideanLin c) u
      _ = ⟪u, (R⁻¹ * A⁻¹ * R⁻¹).toEuclideanLin u⟫ := by
            congr 1; simp [Matrix.toEuclideanLin, Matrix.mul_assoc]
      _ = ⟪u, B⁻¹.toEuclideanLin u⟫ := by rw [← hB_inv]
      _ = ⟪u, (nullDivSpectrum hk hD P i₀)⁻¹ • u⟫ := by rw [hBinv_u]
      _ = (nullDivSpectrum hk hD P i₀)⁻¹ * ⟪u, u⟫ := real_inner_smul_right _ _ _
      _ = (nullDivSpectrum hk hD P i₀)⁻¹ := by rw [hu_inner, mul_one]
  obtain ⟨Q, hQ⟩ := exists_logRatioCoord_eq hk P c
  have hQP : Q ≠ P := by
    rintro rfl
    rw [logRatioCoord_self] at hQ
    rw [← hQ, map_zero, inner_zero_left] at hc_S
    exact zero_ne_one hc_S
  refine ⟨Q, hQP, ?_, ?_⟩
  · rw [klVariance_eq_quadForm hk P Q, hQ]; exact hc_S
  · rw [hQ]; exact hc_Ainv

/-- **Bidirectional strict superiority (`Simulations.tex`, lines 65, 86, 152)**: whenever the
null spectrum $\bm{\lambda}$ of `D` at `P` is not constant, for every level `ε ∈ (0, 1)` there
exist alternatives $Q_1 \neq P$ where the divergence test outperforms the Hoeffding test
($\rho(P, Q_1, \epsilon) < 1$) and $Q_2 \neq P$ where the Hoeffding test outperforms the
divergence test ($\rho(P, Q_2, \epsilon) > 1$). -/
theorem exists_secondOrderRatio_lt_one_and_one_lt {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hnc : ∃ i j : Fin (k - 1), nullDivSpectrum hk hD P i < nullDivSpectrum hk hD P j) :
    (∃ Q₁ : PosPMF k, Q₁ ≠ P ∧ secondOrderRatio hk hD P Q₁ ε < 1) ∧
      (∃ Q₂ : PosPMF k, Q₂ ≠ P ∧ 1 < secondOrderRatio hk hD P Q₂ ε) := by
  let w := nullDivSpectrum hk hD P
  have hw_pos : ∀ i : Fin (k - 1), 0 < w i := nullDivSpectrum_pos hk hD P
  have hne : (Finset.univ : Finset (Fin (k - 1))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hchi_pos : 0 < chiSqInvTail (k - 1) ε := chiSqInvTail_pos (by omega) hε
  have hgen_pos : 0 < genChiSqInvTail w ε := genChiSqInvTail_pos (by omega) hw_pos hε
  have hsq_eq : ∀ {Q : PosPMF k} {i₀ : Fin (k - 1)},
      klVariance P Q = 1 →
      ⟪logRatioCoord hk P Q, (divergenceMatrix hk D P)⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ =
        (w i₀)⁻¹ →
      secondOrderRatio hk hD P Q ε ^ 2 =
        (w i₀)⁻¹ * (genChiSqInvTail w ε / chiSqInvTail (k - 1) ε) := by
    intro Q i₀ hvar hquad
    rw [secondOrderRatio_def, hvar, hquad, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr (hw_pos i₀).le), Real.sq_sqrt hgen_pos.le,
      Real.sq_sqrt zero_le_one, Real.sq_sqrt hchi_pos.le, one_mul]
    ring
  refine ⟨?_, ?_⟩
  · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' hne w
    obtain ⟨Q₁, hQ₁_ne, hQ₁_var, hQ₁_quad⟩ :=
      exists_alternative_along_nullEigenvector hk hD P i_max
    refine ⟨Q₁, hQ₁_ne, ?_⟩
    have hlt := genChiSqInvTail_lt_mul_chiSqInvTail (by omega) hw_pos hnc hε
    rw [hi_max] at hlt
    have hsq_lt : secondOrderRatio hk hD P Q₁ ε ^ 2 < 1 := by
      rw [hsq_eq hQ₁_var hQ₁_quad, inv_mul_lt_iff₀ (hw_pos i_max), mul_one]
      exact (div_lt_iff₀ hchi_pos).mpr hlt
    nlinarith [secondOrderRatio_pos hk hD hQ₁_ne.symm hε]
  · obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' hne w
    obtain ⟨Q₂, hQ₂_ne, hQ₂_var, hQ₂_quad⟩ :=
      exists_alternative_along_nullEigenvector hk hD P i_min
    refine ⟨Q₂, hQ₂_ne, ?_⟩
    have hlt := mul_chiSqInvTail_lt_genChiSqInvTail (by omega) hw_pos hnc hε
    rw [hi_min] at hlt
    have hsq_gt : 1 < secondOrderRatio hk hD P Q₂ ε ^ 2 := by
      rw [hsq_eq hQ₂_var hQ₂_quad, lt_inv_mul_iff₀ (hw_pos i_min), mul_one]
      exact (lt_div_iff₀ hchi_pos).mpr hlt
    nlinarith [secondOrderRatio_pos hk hD hQ₂_ne.symm hε]

end BidirectionalSuperiority

/-! ### 3. Concrete $k = 3$ Mahalanobis witness at $P_0 = (0.15, 0.6, 0.25)$, $\epsilon_0 = 0.02$ -/

section ConcreteMahalanobisWitness

/-- Null distribution $P_0 = (0.15, 0.6, 0.25)$ on `Fin 3` from `Simulations.tex` (`Fig. 1(a)`). -/
def simNullDistP1 : PosPMF 3 :=
  PosPMF.mkOfReal ![15 / 100, 60 / 100, 25 / 100]
    (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

/-- Definitional expansion of `simNullDistP1`. -/
theorem simNullDistP1_def :
    simNullDistP1 =
      PosPMF.mkOfReal ![15 / 100, 60 / 100, 25 / 100]
        (fun i ↦ by fin_cases i <;> norm_num)
        (by simp [Fin.sum_univ_three]; norm_num) := by
  rw [simNullDistP1]

/-- **Intended-domain joint non-vacuity witness (`Simulations.tex`, line 31)**: for $k = 3$,
$P_0 = (0.15, 0.6, 0.25)$, $\epsilon_0 = 0.02$, and the squared Mahalanobis divergence
$D_{\mathrm{SM}}$ with simulation weight `simMahalanobisWeight`, $D_{\mathrm{SM}}$ is a
non-invariant simplex divergence exhibiting both $\rho(P_0, Q_1, \epsilon_0) < 1$ and
$\rho(P_0, Q_2, \epsilon_0) > 1$. -/
theorem exists_simMahalanobis_bidirectional_witness :
    let P₀ : PosPMF 3 := simNullDistP1
    let ε₀ : ℝ := 2 / 100
    let D_SM := mahalanobisSimplexDiv (by omega : 2 ≤ 3) (simMahalanobisWeight (by omega : 2 ≤ 3))
    ∃ hD_SM : IsSimplexDivergence (by omega : 2 ≤ 3) D_SM,
      IsNonInvariantDivergence (by omega : 2 ≤ 3) D_SM ∧
        (∃ Q₁ : PosPMF 3, Q₁ ≠ P₀ ∧ secondOrderRatio (by omega : 2 ≤ 3) hD_SM P₀ Q₁ ε₀ < 1) ∧
        (∃ Q₂ : PosPMF 3, Q₂ ≠ P₀ ∧ 1 < secondOrderRatio (by omega : 2 ≤ 3) hD_SM P₀ Q₂ ε₀) := by
  let hk3 : 2 ≤ 3 := by omega
  let P₀ : PosPMF 3 := simNullDistP1
  let ε₀ : ℝ := 2 / 100
  let D_SM := mahalanobisSimplexDiv hk3 (simMahalanobisWeight hk3)
  let hD_SM : IsSimplexDivergence hk3 D_SM := isSimplexDivergence_simMahalanobis hk3
  have hε₀ : ε₀ ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hnc : ∃ i j : Fin 2, nullDivSpectrum hk3 hD_SM P₀ i < nullDivSpectrum hk3 hD_SM P₀ j := by
    by_contra hcon
    push Not at hcon
    have h01 : nullDivSpectrum hk3 hD_SM P₀ 0 = nullDivSpectrum hk3 hD_SM P₀ 1 :=
      le_antisymm (hcon 1 0) (hcon 0 1)
    let η : ℝ := nullDivSpectrum hk3 hD_SM P₀ 0
    have heig_all : ∀ i : Fin 2, nullDivSpectrum hk3 hD_SM P₀ i = η := fun i ↦ by
      fin_cases i <;> simp [η, h01]
    let S := simplexCovMatrix hk3 P₀
    have hS : S.PosDef := posDef_simplexCovMatrix hk3 P₀
    let R := CFC.sqrt S
    have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
    have hR_det : IsUnit R.det := Ne.isUnit fun h0 ↦ by
      have hdetS : S.det = 0 := by rw [← hR_sq, Matrix.det_mul, h0, zero_mul]
      exact hS.det_pos.ne' hdetS
    have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det
    have hR_inv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_det
    let B := R * divergenceMatrix hk3 D_SM P₀ * R
    have hB : B.IsHermitian :=
      Matrix.isHermitian_sqrt_mul_mul_sqrt S (isHermitian_divergenceMatrix hD_SM P₀)
    have hB_lin : ∀ v : EuclideanSpace ℝ (Fin 2), B.toEuclideanLin v = η • v := by
      intro v
      let b := hB.eigenvectorBasis
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]
      have hterm : ∀ j : Fin 2, B.toEuclideanLin (b.repr v j • b j) = η • (b.repr v j • b j) := by
        intro j
        have hbj : B.toEuclideanLin (b j) = η • b j := by
          have h1 := hB.toEuclideanLin_eigenvectorBasis j
          have hej : hB.eigenvalues j = η := by
            simpa [nullDivSpectrum_def] using heig_all j
          simp [b, hej, h1]
        rw [map_smul, hbj, smul_comm]
      simp_rw [hterm, ← Finset.smul_sum, b.sum_repr v]
    have hB_eq : B = η • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      have hv := congrFun (congrArg WithLp.ofLp (hB_lin (EuclideanSpace.single j 1))) i
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.single, Pi.single_apply, Matrix.one_apply, eq_comm] using hv
    have hR_inv_sq : R⁻¹ * R⁻¹ = simplexFisherMatrix hk3 P₀ := by
      have hinvS : (R⁻¹ * R⁻¹) * S = 1 := by
        rw [← hR_sq]
        calc (R⁻¹ * R⁻¹) * (R * R) = R⁻¹ * (R⁻¹ * R) * R := by simp only [Matrix.mul_assoc]
          _ = R⁻¹ * R := by nth_rw 1 [hR_inv_mul]; rw [Matrix.mul_one]
          _ = 1 := hR_inv_mul
      calc R⁻¹ * R⁻¹ = S⁻¹ := (Matrix.inv_eq_left_inv hinvS).symm
        _ = simplexFisherMatrix hk3 P₀ := inv_simplexCovMatrix hk3 P₀
    have hmat : divergenceMatrix hk3 D_SM P₀ = η • simplexFisherMatrix hk3 P₀ := by
      calc divergenceMatrix hk3 D_SM P₀
          = (R⁻¹ * R) * divergenceMatrix hk3 D_SM P₀ * (R * R⁻¹) := by
              rw [hR_inv_mul, hR_mul_inv, Matrix.one_mul, Matrix.mul_one]
        _ = R⁻¹ * B * R⁻¹ := by dsimp [B]; simp only [Matrix.mul_assoc]
        _ = R⁻¹ * (η • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * R⁻¹ := by rw [hB_eq]
        _ = η • (R⁻¹ * R⁻¹) := by simp
        _ = η • simplexFisherMatrix hk3 P₀ := by rw [hR_inv_sq]
    rw [divergenceMatrix_mahalanobisSimplexDiv hk3 (posDef_simMahalanobisWeight hk3)
      hD_SM.contDiffOn P₀] at hmat
    have h00 := congrFun (congrFun hmat 0) 0
    have h01 := congrFun (congrFun hmat 0) 1
    simp only [simMahalanobisWeight_apply, Matrix.smul_apply, simplexFisherMatrix_apply,
      ↓reduceIte, P₀, simNullDistP1, PosPMF.real_mkOfReal] at h00 h01
    norm_num at h00 h01
    linarith
  exact ⟨hD_SM, isNonInvariantDivergence_simMahalanobis_three,
    exists_secondOrderRatio_lt_one_and_one_lt hk3 hD_SM P₀ hε₀ hnc⟩

end ConcreteMahalanobisWitness

end Papers.arxiv_2403_03537
end
