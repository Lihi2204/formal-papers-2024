module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Tarable, Laura Dossi, Giuseppe
   Virone, Alessandro Nordio, "IRS Configuration Techniques for Ultra Wideband Signals and THz
   Communications", arXiv:2401.05164 (v1), https://arxiv.org/abs/2401.05164v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2401_05164.SystemModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Upper Bound to the End-to-End Communication Rate

This module formalizes Section III and Appendix A of Alberto Tarable, Laura Dossi, Giuseppe
Virone, and Alessandro Nordio, *IRS Configuration Techniques for Ultra Wideband Signals and THz
Communications* (`arXiv:2401.05164v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_05164.det_one_add_inv_smul_eq_prod_eigenvalues`,
  `Papers.arxiv_2401_05164.trace_re_eq_sum_eigenvalues_psd`, and
  `Papers.arxiv_2401_05164.card_nonzero_eigenvalues_eq_rank`: spectral decomposition of
  $\log|\mathbf{I}_{M_2} + N_0^{-1}\mathbf{Q}|$, $\mathrm{tr}\{\mathbf{Q}\}$, and
  $\mathrm{rank}(\mathbf{Q})$ in terms of the non-negative eigenvalues of a positive-semidefinite
  covariance matrix $\mathbf{Q}$.
* `Papers.arxiv_2401_05164.receivedPowerFromGamma_eq_ucqpObjective_transpose`,
  `Papers.arxiv_2401_05164.ucqpObjective_transpose_zero_multipath`, and
  `Papers.arxiv_2401_05164.counterexample_eq_Pr_gamma_without_transpose`: exact quadratic
  expansion of received power
  $P^{\mathrm{rx}}(\boldsymbol{\gamma}) = \mathrm{Re}\{\boldsymbol{\gamma}^{\mathsf{H}}
  \mathbf{T}^{\mathsf{T}}\boldsymbol{\gamma}\} + w + 2\,\mathrm{Re}\{\mathbf{q}^{\mathsf{H}}
  \boldsymbol{\gamma}\}$, symmetry under conjugation when $\bar{\mathbf{H}} = \mathbf{0}$, and an
  explicit $L = 2$ counterexample showing that $\mathbf{T}^{\mathsf{T}}$ cannot be replaced by
  $\mathbf{T}$ when $\bar{\mathbf{H}} \neq \mathbf{0}$.
* `Papers.arxiv_2401_05164.posSemidef_irsCorrelationMatrix`,
  `Papers.arxiv_2401_05164.maxEigenvalue`,
  `Papers.arxiv_2401_05164.quadForm_re_le_card_mul_maxEigenvalue`,
  `Papers.arxiv_2401_05164.crossTerm_re_le_two_sum_norm`, and
  `Papers.arxiv_2401_05164.receivedPower_le_spectral_bound`: positive semidefiniteness of the
  IRS correlation matrix $\mathbf{T}$ and the spectral/Cauchy–Schwarz upper bound
  $P^{\mathrm{rx}}(\boldsymbol{\theta}) \le L\lambda_T^{\max} + w +
  2\sum_{\ell=1}^L |q_\ell|$.
* `Papers.arxiv_2401_05164.proposition_1_rate_upper_bound`,
  `Papers.arxiv_2401_05164.proposition_1_iSup_rate_upper_bound`, and
  `Papers.arxiv_2401_05164.corollary_rank1_rate_upper_bound`: Proposition 1 upper bound on
  $R(\boldsymbol{\theta})$ and $\sup_{\boldsymbol{\theta}} R(\boldsymbol{\theta})$ via concavity
  of $\log(1 + x / N_0)$, and its specialization when $\mathbf{G}(f)$ has rank at most $1$.
* `Papers.arxiv_2401_05164.proposition_2_rank_bound`,
  `Papers.arxiv_2401_05164.proposition_2_rank_bound_of_le`, and
  `Papers.arxiv_2401_05164.proposition_2_irsPathMatrix_rank_bound`: Proposition 2 explicit upper
  bound $r_Q(f)$ on the rank of $\mathbf{Q}(f,\boldsymbol{\theta})$ from the outer-product
  structure $\mathbf{H}_\ell(f) = \mathbf{v}_\ell(f)\mathbf{w}_\ell(f)^{\mathsf{T}}$.
* `Papers.arxiv_2401_05164.remark_2_low_snr_rate_bound`: Remark 2 first-order low-SNR rate
  approximation $R(\boldsymbol{\theta}) = B_1 \log(1 + \eta) + O(\eta^2)$ with explicit remainder
  bound $B_1 \eta^2 / 2$.

## Source correspondence

* Section III, Proposition `prop:1`, Equations `eq:upper_bound`, `eq:upper_bound2`,
  `eq:upper_bound3` (lines 694–714), and Appendix A (lines 1646–1750):
  `det_one_add_inv_smul_eq_prod_eigenvalues`, `trace_re_eq_sum_eigenvalues_psd`,
  `card_nonzero_eigenvalues_eq_rank`, `receivedPowerFromGamma_eq_ucqpObjective_transpose`,
  `posSemidef_irsCorrelationMatrix`, `maxEigenvalue`, `quadForm_re_le_card_mul_maxEigenvalue`,
  `crossTerm_re_le_two_sum_norm`, `receivedPower_le_spectral_bound`,
  `proposition_1_rate_upper_bound`, `proposition_1_iSup_rate_upper_bound`.
* Section III, Equation `eq:upper_bound_rank1` (lines 716–721) and Appendix A (lines 1693–1695):
  `corollary_rank1_rate_upper_bound`, `corollary_rank1_iSup_rate_upper_bound`.
* Section III, Proposition `prop:1bis`, Equation `eq:rank_bound` (lines 727–739), and Appendix A
  (lines 1751–1771): `proposition_2_rank_bound`, `proposition_2_rank_bound_of_le`,
  `proposition_2_irsPathMatrix_rank_bound`.
* Section III, Remark 2 (lines 745–750): `remark_2_low_snr_rate_bound`.

## Formalization Notes

See `README.md#formalization-notes` for the matrix-transpose discrepancy in `eq:upper_bound2`
/ `eq:Pr_gamma` when multipath is present ($\bar{\mathbf{H}} \neq \mathbf{0}$), verified by
`counterexample_eq_Pr_gamma_without_transpose`.
-/

public section

namespace Papers.arxiv_2401_05164

open MeasureTheory Matrix Complex
open scoped Matrix ComplexOrder

/-! ### Eigenvalue Decomposition of Received Covariance (`app:prop:1`, lines 1648–1670) -/

/-- Helper lemma: conjugation by a unitary matrix preserves the determinant. -/
private theorem det_conjStarAlgAut_unitary {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℂ)) (M : Matrix (Fin n) (Fin n) ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U M).det = M.det := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul]
  have hU : (U : Matrix (Fin n) (Fin n) ℂ) * (star U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  calc
    (U : Matrix (Fin n) (Fin n) ℂ).det * M.det * (star U : Matrix (Fin n) (Fin n) ℂ).det
      = M.det * ((U : Matrix (Fin n) (Fin n) ℂ).det *
          (star U : Matrix (Fin n) (Fin n) ℂ).det) := by ring
    _ = M.det * ((U : Matrix (Fin n) (Fin n) ℂ) * (star U : Matrix (Fin n) (Fin n) ℂ)).det := by
        rw [← Matrix.det_mul]
    _ = M.det := by rw [hU, Matrix.det_one, mul_one]

/-- For a positive-semidefinite covariance matrix $\mathbf{Q} \in \mathbb{C}^{M_2 \times M_2}$
with eigenvalues $\lambda_{Q,i} \ge 0$, the real part of the determinant
$\det(\mathbf{I}_{M_2} + N_0^{-1}\mathbf{Q})$ equals
$\prod_{i=1}^{M_2} (1 + \lambda_{Q,i} / N_0)$. -/
theorem det_one_add_inv_smul_eq_prod_eigenvalues {M₂ : ℕ}
    {Q : Matrix (Fin M₂) (Fin M₂) ℂ} (hQ : Q.PosSemidef) (N₀ : ℝ) :
    ((1 + ((N₀ : ℂ)⁻¹ • Q)).det).re = ∏ i : Fin M₂, (1 + hQ.1.eigenvalues i / N₀) := by
  let U := hQ.1.eigenvectorUnitary
  let D : Matrix (Fin M₂) (Fin M₂) ℂ :=
    Matrix.diagonal (fun i : Fin M₂ ↦ (hQ.1.eigenvalues i : ℂ))
  have hSpec : Q = Unitary.conjStarAlgAut ℂ _ U D := hQ.1.spectral_theorem
  have hConjOne : Unitary.conjStarAlgAut ℂ _ U (1 : Matrix (Fin M₂) (Fin M₂) ℂ) = 1 :=
    map_one (Unitary.conjStarAlgAut ℂ _ U)
  have hConjMat :
      1 + ((N₀ : ℂ)⁻¹ • Q) =
        Unitary.conjStarAlgAut ℂ _ U (1 + ((N₀ : ℂ)⁻¹ • D)) := by
    rw [map_add, map_smul, hConjOne, ← hSpec]
  have hDiag :
      (1 + ((N₀ : ℂ)⁻¹ • D)) =
        Matrix.diagonal (fun i : Fin M₂ ↦ (1 + hQ.1.eigenvalues i / N₀ : ℝ) : Fin M₂ → ℂ) := by
    ext i j
    simp only [D, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs with hij
    · subst hij
      simp [div_eq_inv_mul]
    · simp
  rw [hConjMat, det_conjStarAlgAut_unitary, hDiag, Matrix.det_diagonal]
  have hProd :
      (∏ i : Fin M₂, ((1 + hQ.1.eigenvalues i / N₀ : ℝ) : ℂ)) =
        ((∏ i : Fin M₂, (1 + hQ.1.eigenvalues i / N₀) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hProd, Complex.ofReal_re]

/-- The real part of the trace of a positive-semidefinite matrix $\mathbf{Q}$ equals the sum of
its eigenvalues. -/
theorem trace_re_eq_sum_eigenvalues_psd {M₂ : ℕ}
    {Q : Matrix (Fin M₂) (Fin M₂) ℂ} (hQ : Q.PosSemidef) :
    Q.trace.re = ∑ i : Fin M₂, hQ.1.eigenvalues i := by
  rw [hQ.1.trace_eq_sum_eigenvalues]
  simp

/-- The number of nonzero eigenvalues of a positive-semidefinite matrix $\mathbf{Q}$ equals
its matrix rank $\mathrm{rank}(\mathbf{Q})$. -/
theorem card_nonzero_eigenvalues_eq_rank {M₂ : ℕ}
    {Q : Matrix (Fin M₂) (Fin M₂) ℂ} (hQ : Q.PosSemidef) :
    (Finset.univ.filter fun i : Fin M₂ ↦ hQ.1.eigenvalues i ≠ 0).card = Q.rank := by
  rw [hQ.1.rank_eq_rank_diagonal, Matrix.rank_diagonal, Fintype.card_subtype]

/-- Helper lemma: sorted eigenvalues of a positive-semidefinite matrix vanish from any rank upper
bound $r \ge \mathrm{rank}(\mathbf{Q})$ onward, expressing
$\log \det(\mathbf{I} + N_0^{-1}\mathbf{Q})$ as a sum over the top $\min(M_2, r_Q)$ modes. -/
private theorem log_det_one_add_inv_smul_eq_sum_modes {M₂ : ℕ}
    {Q : Matrix (Fin M₂) (Fin M₂) ℂ} (hQ : Q.PosSemidef) {N₀ : ℝ} (hN₀ : 0 < N₀)
    {rQ : ℕ} (hrQ : Q.rank ≤ rQ) :
    let lam : Fin M₂ → ℝ :=
      fun m ↦ hQ.1.eigenvalues₀ (m.cast (Fintype.card_fin M₂).symm)
    let S : Finset (Fin M₂) := Finset.univ.filter (fun m : Fin M₂ ↦ m.val + 1 ≤ rQ)
    (∀ m : Fin M₂, 0 ≤ lam m) ∧
      (∑ m ∈ S, lam m = Q.trace.re) ∧
      (Real.log ((1 + ((N₀ : ℂ)⁻¹ • Q)).det.re) = ∑ m ∈ S, Real.log (1 + lam m / N₀)) := by
  intro lam S
  let e : Fin (Fintype.card (Fin M₂)) ≃ Fin M₂ :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M₂)))
  have hLamEq : ∀ m : Fin M₂, lam m = hQ.1.eigenvalues (e (m.cast (Fintype.card_fin M₂).symm)) :=
    fun m ↦ by
      dsimp [lam, Matrix.IsHermitian.eigenvalues]
      rw [Equiv.symm_apply_apply]
  have hLamNonneg : ∀ m : Fin M₂, 0 ≤ lam m := fun m ↦ by
    rw [hLamEq]
    exact hQ.eigenvalues_nonneg _
  have hLamAnti : Antitone lam := fun m₁ m₂ hm ↦ hQ.1.eigenvalues₀_antitone hm
  let σ : Fin M₂ ≃ Fin M₂ := (finCongr (Fintype.card_fin M₂).symm).trans e
  have hLamPerm : ∀ m : Fin M₂, lam m = hQ.1.eigenvalues (σ m) := fun m ↦ hLamEq m
  have hCardNz : (Finset.univ.filter fun m : Fin M₂ ↦ lam m ≠ 0).card = Q.rank := by
    rw [← card_nonzero_eigenvalues_eq_rank hQ]
    refine Finset.card_bij (fun m _ ↦ σ m) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hLamPerm] at hm ⊢
      exact hm
    · intro m₁ _ m₂ _ hEq
      exact σ.injective hEq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
      simp [hLamPerm, hi]
  have hVanish : ∀ m : Fin M₂, m ∉ S → lam m = 0 := by
    intro m hm
    by_contra hne
    have hPos : 0 < lam m := lt_of_le_of_ne (hLamNonneg m) (Ne.symm hne)
    have hSub :
        Finset.univ.filter (fun k : Fin M₂ ↦ k.val ≤ m.val) ⊆
          Finset.univ.filter (fun k : Fin M₂ ↦ lam k ≠ 0) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hkPos : 0 < lam k := lt_of_lt_of_le hPos (hLamAnti hk)
      exact hkPos.ne'
    have hCardLe := Finset.card_le_card hSub
    have hCardPrefix :
        (Finset.univ.filter (fun k : Fin M₂ ↦ k.val ≤ m.val)).card = m.val + 1 := by
      have hBij :
          (Finset.univ.filter (fun k : Fin M₂ ↦ k.val ≤ m.val)).card =
            (Finset.range (m.val + 1)).card := by
        refine Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
        · intro k₁ _ k₂ _ hEq
          exact Fin.ext hEq
        · intro a ha
          have haLt : a < m.val + 1 := Finset.mem_range.mp ha
          refine ⟨⟨a, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ haLt) m.isLt⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.le_of_lt_succ haLt
      rw [hBij, Finset.card_range]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm
    omega
  refine ⟨hLamNonneg, ?_, ?_⟩
  · have hSum : ∑ m ∈ S, lam m = ∑ m : Fin M₂, lam m :=
      Finset.sum_subset (Finset.subset_univ S) fun m _ hm ↦ hVanish m hm
    rw [hSum, trace_re_eq_sum_eigenvalues_psd hQ]
    exact Fintype.sum_equiv σ lam hQ.1.eigenvalues hLamPerm
  · rw [det_one_add_inv_smul_eq_prod_eigenvalues hQ N₀]
    have hProdEq :
        (∏ i : Fin M₂, (1 + hQ.1.eigenvalues i / N₀)) =
          ∏ m : Fin M₂, (1 + lam m / N₀) :=
      (Fintype.prod_equiv σ (fun m ↦ 1 + lam m / N₀)
        (fun i ↦ 1 + hQ.1.eigenvalues i / N₀) (fun m ↦ by rw [hLamPerm])).symm
    have hProdSub :
        (∏ m : Fin M₂, (1 + lam m / N₀)) = ∏ m ∈ S, (1 + lam m / N₀) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ S) fun m _ hm ↦ ?_
      rw [hVanish m hm, zero_div, add_zero]
    rw [hProdEq, hProdSub, Real.log_prod]
    intro m _
    have hTermPos : 0 < 1 + lam m / N₀ := by
      have : 0 ≤ lam m / N₀ := div_nonneg (hLamNonneg m) hN₀.le
      linarith
    exact hTermPos.ne'

/-! ### Received Power Quadratic Identity & Counterexample (`eq:upper_bound2`, `eq:Pr_gamma`) -/

/-- Helper lemma: pointwise expansion of the real part of the received power integrand
$\mathrm{tr}\{\mathbf{H}(f,\boldsymbol{\gamma})\mathbf{G}(f)
\mathbf{H}^{\mathsf{H}}(f,\boldsymbol{\gamma})\}$ when $\mathbf{G}(f)$ is Hermitian. -/
private theorem trace_receivedCovariance_channelMatrixFromGamma {M₁ M₂ L : ℕ}
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (f : ℝ) (hGf : (G f).IsHermitian) (γ : Fin L → ℂ) :
    (receivedCovariance (channelMatrixFromGamma H HBar f γ) (G f)).trace.re =
      (∑ ℓ : Fin L, ∑ ℓ' : Fin L,
        γ ℓ * star (γ ℓ') * (H ℓ f * G f * (H ℓ' f)ᴴ).trace).re +
      (receivedCovariance (HBar f) (G f)).trace.re +
      2 * (∑ ℓ : Fin L, γ ℓ * (H ℓ f * G f * (HBar f)ᴴ).trace).re := by
  let A : Matrix (Fin M₂) (Fin M₁) ℂ := ∑ ℓ : Fin L, γ ℓ • H ℓ f
  have hExpand :
      receivedCovariance (channelMatrixFromGamma H HBar f γ) (G f) =
        A * G f * Aᴴ + receivedCovariance (HBar f) (G f) +
          (A * G f * (HBar f)ᴴ + HBar f * G f * Aᴴ) := by
    rw [receivedCovariance_def, receivedCovariance_def, channelMatrixFromGamma_def]
    change (A + HBar f) * G f * (A + HBar f)ᴴ = _
    rw [conjTranspose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  have hQuad :
      (A * G f * Aᴴ).trace =
        ∑ ℓ : Fin L, ∑ ℓ' : Fin L, γ ℓ * star (γ ℓ') * (H ℓ f * G f * (H ℓ' f)ᴴ).trace := by
    simp only [A, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    ring
  have hCrossConj :
      (HBar f * G f * Aᴴ).trace = star (A * G f * (HBar f)ᴴ).trace := by
    rw [← trace_conjTranspose]
    congr 1
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hGf.eq]
  have hCrossSum :
      (A * G f * (HBar f)ᴴ).trace = ∑ ℓ : Fin L, γ ℓ * (H ℓ f * G f * (HBar f)ᴴ).trace := by
    simp only [A, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
  have hCrossRe :
      ((A * G f * (HBar f)ᴴ + HBar f * G f * Aᴴ).trace).re =
        2 * (∑ ℓ : Fin L, γ ℓ * (H ℓ f * G f * (HBar f)ᴴ).trace).re := by
    rw [trace_add, hCrossConj, Complex.add_re, Complex.star_def, Complex.conj_re, hCrossSum]
    ring
  rw [hExpand, trace_add, trace_add, Complex.add_re, Complex.add_re, hQuad, hCrossRe]

/-- Exact quadratic expansion of total received power (`eq:upper_bound2`, `eq:Pr_gamma`, lines 699 &
1702–1709): for any $\boldsymbol{\gamma} \in \mathbb{C}^L$,
$$P^{\mathrm{rx}}(\boldsymbol{\gamma}) =
\mathrm{Re}\{\boldsymbol{\gamma}^{\mathsf{H}}\mathbf{T}^{\mathsf{T}}\boldsymbol{\gamma}\} + w +
2\,\mathrm{Re}\{\mathbf{q}^{\mathsf{H}}\boldsymbol{\gamma}\},$$
where the transpose $\mathbf{T}^{\mathsf{T}}$ arises from the index pairing
$\gamma_\ell \gamma_{\ell'}^* [\mathbf{T}]_{\ell,\ell'}$. -/
theorem receivedPowerFromGamma_eq_ucqpObjective_transpose {M₁ M₂ L : ℕ}
    (B : Set ℝ) (hB : MeasurableSet B)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).IsHermitian)
    (hIntT : ∀ ℓ ℓ' : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (H ℓ' f)ᴴ).trace) B)
    (hIntW : IntegrableOn (fun f ↦ (receivedCovariance (HBar f) (G f)).trace.re) B)
    (hIntQ : ∀ ℓ : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (HBar f)ᴴ).trace) B)
    (γ : Fin L → ℂ) :
    receivedPowerFromGamma B H HBar G γ =
      ucqpObjective (irsCorrelationMatrix B H G)ᵀ (multipathPower B HBar G)
        (crossCorrelationVector B H HBar G) γ := by
  let fT : ℝ → ℂ := fun f ↦
    ∑ ℓ : Fin L, ∑ ℓ' : Fin L, γ ℓ * star (γ ℓ') * (H ℓ f * G f * (H ℓ' f)ᴴ).trace
  let fW : ℝ → ℝ := fun f ↦ (receivedCovariance (HBar f) (G f)).trace.re
  let fQ : ℝ → ℂ := fun f ↦ ∑ ℓ : Fin L, γ ℓ * (H ℓ f * G f * (HBar f)ᴴ).trace
  have hfTInt : IntegrableOn fT B :=
    integrable_finsetSum Finset.univ fun ℓ _ ↦
      integrable_finsetSum Finset.univ fun ℓ' _ ↦ (hIntT ℓ ℓ').const_mul _
  have hfQInt : IntegrableOn fQ B :=
    integrable_finsetSum Finset.univ fun ℓ _ ↦ (hIntQ ℓ).const_mul _
  have hfTRe : IntegrableOn (fun f ↦ (fT f).re) B := hfTInt.re
  have hfQRe : IntegrableOn (fun f ↦ (fQ f).re) B := hfQInt.re
  have hfTW : IntegrableOn (fun f ↦ (fT f).re + fW f) B := hfTRe.add hIntW
  have hfQ2 : IntegrableOn (fun f ↦ 2 * (fQ f).re) B := hfQRe.const_mul 2
  have hCongr :
      ∀ f ∈ B,
        (receivedCovariance (channelMatrixFromGamma H HBar f γ) (G f)).trace.re =
          (fT f).re + fW f + 2 * (fQ f).re :=
    fun f hf ↦ trace_receivedCovariance_channelMatrixFromGamma H HBar G f (hG f hf) γ
  rw [receivedPowerFromGamma_def, setIntegral_congr_fun hB hCongr,
    integral_add hfTW hfQ2, integral_add hfTRe hIntW, integral_const_mul]
  have hTerm1 :
      (∫ f in B, (fT f).re) = (star γ ⬝ᵥ ((irsCorrelationMatrix B H G)ᵀ *ᵥ γ)).re := by
    simp only [← RCLike.re_to_complex, integral_re hfTInt]
    congr 1
    simp only [fT, dotProduct, mulVec, Pi.star_apply, transpose_apply, irsCorrelationMatrix_apply]
    rw [integral_finsetSum Finset.univ fun ℓ _ ↦
      integrable_finsetSum Finset.univ fun ℓ' _ ↦ (hIntT ℓ ℓ').const_mul _]
    simp_rw [integral_finsetSum Finset.univ fun ℓ' _ ↦ (hIntT _ ℓ').const_mul _]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [integral_const_mul]
    ring
  let q : Fin L → ℂ := crossCorrelationVector B H HBar G
  have hTerm3 : (∫ f in B, (fQ f).re) = (star q ⬝ᵥ γ).re := by
    simp only [← RCLike.re_to_complex, integral_re hfQInt]
    congr 1
    simp only [fQ, q, dotProduct, Pi.star_apply, crossCorrelationVector_apply, star_star]
    rw [integral_finsetSum Finset.univ fun ℓ _ ↦ (hIntQ ℓ).const_mul _]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [integral_const_mul, mul_comm]
  rw [hTerm1, hTerm3, multipathPower_def, ucqpObjective_def]

/-- Phase-vector specialization of `receivedPowerFromGamma_eq_ucqpObjective_transpose`. -/
theorem receivedPower_eq_ucqpObjective_transpose {M₁ M₂ L : ℕ}
    (B : Set ℝ) (hB : MeasurableSet B)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).IsHermitian)
    (hIntT : ∀ ℓ ℓ' : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (H ℓ' f)ᴴ).trace) B)
    (hIntW : IntegrableOn (fun f ↦ (receivedCovariance (HBar f) (G f)).trace.re) B)
    (hIntQ : ∀ ℓ : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (HBar f)ᴴ).trace) B)
    (θ : Fin L → ℝ) :
    receivedPower B H HBar G θ =
      ucqpObjective (irsCorrelationMatrix B H G)ᵀ (multipathPower B HBar G)
        (crossCorrelationVector B H HBar G) (phaseShiftVector θ) :=
  receivedPowerFromGamma_eq_ucqpObjective_transpose B hB H HBar G hG hIntT hIntW hIntQ
    (phaseShiftVector θ)

/-- When $\bar{\mathbf{H}} = \mathbf{0}$ ($w = 0, \mathbf{q} = \mathbf{0}$), evaluating the UCQP
objective at $\mathbf{T}^{\mathsf{T}}$ and $\boldsymbol{\gamma}$ equals evaluating it at
$\mathbf{T}$ and $\boldsymbol{\gamma}^*$. -/
theorem ucqpObjective_transpose_zero_multipath {L : ℕ}
    (T : Matrix (Fin L) (Fin L) ℂ) (γ : Fin L → ℂ) :
    ucqpObjective Tᵀ 0 0 γ = ucqpObjective T 0 0 (star γ) := by
  simp only [ucqpObjective_zero_multipath]
  congr 1
  simp only [dotProduct, mulVec, Pi.star_apply, transpose_apply, star_star]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Consequently, in the zero-multipath case ($\bar{\mathbf{H}} = \mathbf{0}$), the supremum over
unimodular $\boldsymbol{\gamma}$ is identical for $\mathbf{T}^{\mathsf{T}}$ and $\mathbf{T}$. -/
theorem iSup_ucqpObjective_transpose_zero_multipath {L : ℕ}
    (T : Matrix (Fin L) (Fin L) ℂ) :
    (⨆ γ : {γ : Fin L → ℂ // IsUnimodular γ}, ucqpObjective Tᵀ 0 0 γ.1) =
      ⨆ γ : {γ : Fin L → ℂ // IsUnimodular γ}, ucqpObjective T 0 0 γ.1 := by
  have : Nonempty {γ : Fin L → ℂ // IsUnimodular γ} :=
    ⟨⟨phaseShiftVector default, isUnimodular_phaseShiftVector default⟩⟩
  have hBdd : ∀ M : Matrix (Fin L) (Fin L) ℂ,
      BddAbove (Set.range fun γ : {γ : Fin L → ℂ // IsUnimodular γ} ↦ ucqpObjective M 0 0 γ.1) := by
    intro M
    refine ⟨∑ i : Fin L, ∑ j : Fin L, ‖M i j‖, ?_⟩
    rintro _ ⟨⟨γ, hγ⟩, rfl⟩
    simp only [ucqpObjective_zero_multipath, dotProduct, mulVec, Pi.star_apply]
    calc
      (∑ i : Fin L, star (γ i) * ∑ j : Fin L, M i j * γ j).re
        ≤ ‖∑ i : Fin L, star (γ i) * ∑ j : Fin L, M i j * γ j‖ := Complex.re_le_norm _
      _ ≤ ∑ i : Fin L, ‖star (γ i) * ∑ j : Fin L, M i j * γ j‖ := norm_sum_le _ _
      _ = ∑ i : Fin L, ‖∑ j : Fin L, M i j * γ j‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_star, hγ.norm_eq_one i, one_mul]
      _ ≤ ∑ i : Fin L, ∑ j : Fin L, ‖M i j * γ j‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ = ∑ i : Fin L, ∑ j : Fin L, ‖M i j‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, hγ.norm_eq_one j, mul_one]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun γ ↦ ?_
    rw [ucqpObjective_transpose_zero_multipath T γ.1]
    exact le_ciSup (hBdd T) ⟨star γ.1, γ.2.star⟩
  · refine ciSup_le fun γ ↦ ?_
    have hEq : ucqpObjective T 0 0 γ.1 = ucqpObjective Tᵀ 0 0 (star γ.1) := by
      rw [ucqpObjective_transpose_zero_multipath T (star γ.1), star_star]
    rw [hEq]
    exact le_ciSup (hBdd Tᵀ) ⟨star γ.1, γ.2.star⟩

/-- Explicit counterexample ($L = 2, M_1 = 1, M_2 = 1$) demonstrating that when
$\bar{\mathbf{H}} \neq \mathbf{0}$, omitting the transpose on $\mathbf{T}$ in `eq:upper_bound2`
/ `eq:Pr_gamma` fails ($1 \neq 5$, and $0 \neq 4$ for the quadratic term alone). -/
theorem counterexample_eq_Pr_gamma_without_transpose :
    let B : Set ℝ := Set.Icc 0 1
    let H : Fin 2 → ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
      ![fun _ ↦ !![1], fun _ ↦ !![Complex.I]]
    let HBar : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ !![1]
    let G : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ !![1]
    let γ : Fin 2 → ℂ := ![1, Complex.I]
    IsUnimodular γ ∧
      receivedPowerFromGamma B H HBar G γ = 1 ∧
      ucqpObjective (irsCorrelationMatrix B H G)ᵀ (multipathPower B HBar G)
        (crossCorrelationVector B H HBar G) γ = 1 ∧
      ucqpObjective (irsCorrelationMatrix B H G) (multipathPower B HBar G)
        (crossCorrelationVector B H HBar G) γ = 5 ∧
      receivedPowerFromGamma B H HBar G γ ≠
        ucqpObjective (irsCorrelationMatrix B H G) (multipathPower B HBar G)
          (crossCorrelationVector B H HBar G) γ ∧
      receivedPowerFromGamma B H 0 G γ = 0 ∧
      ucqpObjective (irsCorrelationMatrix B H G) 0 0 γ = 4 := by
  intro B H HBar G γ
  have hVol : (volume B).toReal = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have hIntConst : ∀ c : ℂ, (∫ _ in B, c) = c := fun c ↦ by
    rw [setIntegral_const, Measure.real_def, hVol, one_smul]
  have hIntConstReal : ∀ c : ℝ, (∫ _ in B, c) = c := fun c ↦ by
    rw [setIntegral_const, Measure.real_def, hVol, one_smul]
  have hUnimod : IsUnimodular γ := by
    intro ℓ
    fin_cases ℓ <;> simp [γ]
  have hPr : receivedPowerFromGamma B H HBar G γ = 1 := by
    have hEq : ∀ f : ℝ,
        (receivedCovariance (channelMatrixFromGamma H HBar f γ) (G f)).trace.re = 1 := by
      intro f
      simp [receivedCovariance_def, channelMatrixFromGamma_def, Fin.sum_univ_two,
        H, HBar, G, γ, Matrix.trace, Matrix.vecMul, Matrix.conjTranspose_apply, dotProduct,
        Complex.I_mul_I]
    simp only [receivedPowerFromGamma_def, hEq, hIntConstReal]
  have hPrZero : receivedPowerFromGamma B H 0 G γ = 0 := by
    have hEq : ∀ f : ℝ,
        (receivedCovariance (channelMatrixFromGamma H 0 f γ) (G f)).trace.re = 0 := by
      intro f
      simp [receivedCovariance_def, channelMatrixFromGamma_def, Fin.sum_univ_two,
        H, G, γ, Matrix.trace, Complex.I_mul_I]
    simp only [receivedPowerFromGamma_def, hEq, hIntConstReal]
  have hT00 : irsCorrelationMatrix B H G 0 0 = 1 := by
    have hEq : ∀ f : ℝ, (H 0 f * G f * (H 0 f)ᴴ).trace = 1 := fun f ↦ by
      simp [H, G, Matrix.trace, Matrix.vecMul, Matrix.conjTranspose_apply, dotProduct]
    simp only [irsCorrelationMatrix_apply, hEq, hIntConst]
  have hT01 : irsCorrelationMatrix B H G 0 1 = -Complex.I := by
    have hEq : ∀ f : ℝ, (H 0 f * G f * (H 1 f)ᴴ).trace = -Complex.I := fun f ↦ by
      simp [H, G, Matrix.trace, Matrix.vecMul, Matrix.conjTranspose_apply, dotProduct]
    simp only [irsCorrelationMatrix_apply, hEq, hIntConst]
  have hT10 : irsCorrelationMatrix B H G 1 0 = Complex.I := by
    have hEq : ∀ f : ℝ, (H 1 f * G f * (H 0 f)ᴴ).trace = Complex.I := fun f ↦ by
      simp [H, G, Matrix.trace, Matrix.vecMul, Matrix.conjTranspose_apply, dotProduct]
    simp only [irsCorrelationMatrix_apply, hEq, hIntConst]
  have hT11 : irsCorrelationMatrix B H G 1 1 = 1 := by
    have hEq : ∀ f : ℝ, (H 1 f * G f * (H 1 f)ᴴ).trace = 1 := fun f ↦ by
      simp [H, G, Matrix.trace, Matrix.vecMul, Matrix.conjTranspose_apply, dotProduct]
    simp only [irsCorrelationMatrix_apply, hEq, hIntConst]
  have hW : multipathPower B HBar G = 1 := by
    have hEq : ∀ f : ℝ, (receivedCovariance (HBar f) (G f)).trace.re = 1 := fun f ↦ by
      simp [receivedCovariance_def, HBar, G, Matrix.trace, Matrix.vecMul,
        Matrix.conjTranspose_apply, dotProduct]
    simp only [multipathPower_def, hEq, hIntConstReal]
  have hQ0 : crossCorrelationVector B H HBar G 0 = 1 := by
    have hEq : ∀ f : ℝ, (H 0 f * G f * (HBar f)ᴴ).trace = 1 := fun f ↦ by
      simp [H, HBar, G, Matrix.trace, Matrix.vecMul, Matrix.conjTranspose_apply, dotProduct]
    simp only [crossCorrelationVector_apply, hEq, hIntConst, star_one]
  have hQ1 : crossCorrelationVector B H HBar G 1 = -Complex.I := by
    have hEq : ∀ f : ℝ, (H 1 f * G f * (HBar f)ᴴ).trace = Complex.I := fun f ↦ by
      simp [H, HBar, G, Matrix.trace, Matrix.vecMul, Matrix.conjTranspose_apply, dotProduct]
    simp only [crossCorrelationVector_apply, hEq, hIntConst, Complex.star_def, Complex.conj_I]
  have hObjTrans :
      ucqpObjective (irsCorrelationMatrix B H G)ᵀ (multipathPower B HBar G)
        (crossCorrelationVector B H HBar G) γ = 1 := by
    simp only [ucqpObjective_def, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply,
      transpose_apply, hT00, hT01, hT10, hT11, hW, hQ0, hQ1]
    simp [γ, Complex.I_mul_I]
  have hObjNoTrans :
      ucqpObjective (irsCorrelationMatrix B H G) (multipathPower B HBar G)
        (crossCorrelationVector B H HBar G) γ = 5 := by
    simp only [ucqpObjective_def, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply,
      hT00, hT01, hT10, hT11, hW, hQ0, hQ1]
    simp [γ, Complex.I_mul_I]
    norm_num
  have hObjZeroNoTrans : ucqpObjective (irsCorrelationMatrix B H G) 0 0 γ = 4 := by
    simp only [ucqpObjective_zero_multipath, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply,
      hT00, hT01, hT10, hT11]
    simp [γ, Complex.I_mul_I]
    norm_num
  refine ⟨hUnimod, hPr, hObjTrans, hObjNoTrans, ?_, hPrZero, hObjZeroNoTrans⟩
  rw [hPr, hObjNoTrans]
  norm_num

/-! ### Spectral and Cauchy–Schwarz Upper Bounds (`eq:relax`, `eq:relax2`, lines 1731–1750) -/

/-- When $\mathbf{G}(f)$ is Hermitian for all $f \in \mathcal{B}$, the IRS spatial-frequency
correlation matrix $\mathbf{T}$ is Hermitian. -/
theorem isHermitian_irsCorrelationMatrix_of_mem {M₁ M₂ L : ℕ}
    (B : Set ℝ) (hB : MeasurableSet B)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (hG : ∀ f ∈ B, (G f).IsHermitian) :
    (irsCorrelationMatrix B H G).IsHermitian := by
  ext ℓ ℓ'
  rw [conjTranspose_apply, irsCorrelationMatrix_apply, irsCorrelationMatrix_apply,
    Complex.star_def, ← integral_conj]
  refine setIntegral_congr_fun hB fun f hf ↦ ?_
  rw [← Complex.star_def, ← trace_conjTranspose]
  congr 1
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, (hG f hf).eq]

/-- When $\mathbf{G}(f)$ is positive semidefinite for all $f \in \mathcal{B}$ and the pairwise
trace integrands are Bochner integrable on $\mathcal{B}$, the IRS correlation matrix $\mathbf{T}$
is positive semidefinite. -/
theorem posSemidef_irsCorrelationMatrix {M₁ M₂ L : ℕ}
    (B : Set ℝ) (hB : MeasurableSet B)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (hG : ∀ f ∈ B, (G f).PosSemidef)
    (hInt : ∀ ℓ ℓ' : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (H ℓ' f)ᴴ).trace) B) :
    (irsCorrelationMatrix B H G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_irsCorrelationMatrix_of_mem B hB H G fun f hf ↦ (hG f hf).1) fun x ↦ ?_
  let g : ℝ → ℂ := fun f ↦
    ((∑ ℓ : Fin L, star (x ℓ) • H ℓ f) * G f * (∑ ℓ' : Fin L, star (x ℓ') • H ℓ' f)ᴴ).trace
  have hPoint : ∀ f : ℝ,
      g f = ∑ ℓ : Fin L, ∑ ℓ' : Fin L, star (x ℓ) * x ℓ' * (H ℓ f * G f * (H ℓ' f)ᴴ).trace := by
    intro f
    simp only [g, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, star_star]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    ring
  have hQuadEq :
      star x ⬝ᵥ (irsCorrelationMatrix B H G *ᵥ x) = ∫ f in B, g f := by
    simp_rw [hPoint]
    rw [integral_finsetSum Finset.univ fun ℓ _ ↦
      integrable_finsetSum Finset.univ fun ℓ' _ ↦ (hInt ℓ ℓ').const_mul _]
    simp only [dotProduct, mulVec, Pi.star_apply, irsCorrelationMatrix_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun ℓ' _ ↦ (hInt ℓ ℓ').const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    rw [integral_const_mul]
    ring
  have hgPsd : ∀ f ∈ B, (g f).re ≥ 0 ∧ (g f).im = 0 := by
    intro f hf
    have hPsd : ((∑ ℓ : Fin L, star (x ℓ) • H ℓ f) * G f *
        (∑ ℓ' : Fin L, star (x ℓ') • H ℓ' f)ᴴ).PosSemidef :=
      (hG f hf).mul_mul_conjTranspose_same _
    exact ⟨trace_re_nonneg_of_posSemidef hPsd, trace_im_eq_zero_of_posSemidef hPsd⟩
  have hgInt : IntegrableOn g B := by
    have hEq : g = fun f ↦
        ∑ ℓ : Fin L, ∑ ℓ' : Fin L, star (x ℓ) * x ℓ' * (H ℓ f * G f * (H ℓ' f)ᴴ).trace :=
      funext hPoint
    rw [hEq]
    exact integrable_finsetSum Finset.univ fun ℓ _ ↦
      integrable_finsetSum Finset.univ fun ℓ' _ ↦ (hInt ℓ ℓ').const_mul _
  rw [hQuadEq, Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · change 0 ≤ RCLike.re (∫ f in B, g f)
    rw [← integral_re hgInt]
    exact setIntegral_nonneg hB fun f hf ↦ (hgPsd f hf).1
  · have hIm : ∀ f ∈ B, RCLike.im (g f) = 0 := fun f hf ↦ (hgPsd f hf).2
    change 0 = RCLike.im (∫ f in B, g f)
    rw [← integral_im hgInt, setIntegral_congr_fun hB hIm, integral_zero]

/-- Maximum eigenvalue $\lambda_T^{\max}$ of a nonempty ($L \ge 1$) Hermitian matrix
$\mathbf{T} \in \mathbb{C}^{L \times L}$. -/
@[expose] noncomputable def maxEigenvalue {L : ℕ} [NeZero L]
    {T : Matrix (Fin L) (Fin L) ℂ} (hT : T.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hT.eigenvalues

theorem maxEigenvalue_def {L : ℕ} [NeZero L]
    {T : Matrix (Fin L) (Fin L) ℂ} (hT : T.IsHermitian) :
    maxEigenvalue hT = Finset.univ.sup' Finset.univ_nonempty hT.eigenvalues := rfl

theorem eigenvalue_le_maxEigenvalue {L : ℕ} [NeZero L]
    {T : Matrix (Fin L) (Fin L) ℂ} (hT : T.IsHermitian) (i : Fin L) :
    hT.eigenvalues i ≤ maxEigenvalue hT :=
  Finset.le_sup' hT.eigenvalues (Finset.mem_univ i)

theorem maxEigenvalue_nonneg {L : ℕ} [NeZero L]
    {T : Matrix (Fin L) (Fin L) ℂ} (hT : T.PosSemidef) :
    0 ≤ maxEigenvalue hT.1 := by
  let i₀ : Fin L := ⟨0, NeZero.pos L⟩
  exact (hT.eigenvalues_nonneg i₀).trans (eigenvalue_le_maxEigenvalue hT.1 i₀)

/-- Rayleigh-quotient spectral bound (`eq:relax2`, line 1734): for any Hermitian
$\mathbf{T} \in \mathbb{C}^{L \times L}$ ($L \ge 1$) and unimodular vector
$\boldsymbol{\gamma} \in \mathbb{C}^L$,
$\mathrm{Re}\{\boldsymbol{\gamma}^{\mathsf{H}}\mathbf{T}\boldsymbol{\gamma}\} \le
L\,\lambda_T^{\max}$. -/
theorem quadForm_re_le_card_mul_maxEigenvalue {L : ℕ} [NeZero L]
    {T : Matrix (Fin L) (Fin L) ℂ} (hT : T.IsHermitian)
    {γ : Fin L → ℂ} (hγ : IsUnimodular γ) :
    (star γ ⬝ᵥ (T *ᵥ γ)).re ≤ (L : ℝ) * maxEigenvalue hT := by
  let U : Matrix (Fin L) (Fin L) ℂ := (hT.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℂ)
  let D : Matrix (Fin L) (Fin L) ℂ :=
    Matrix.diagonal (fun i : Fin L ↦ (hT.eigenvalues i : ℂ))
  have hSpec : T = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hT.spectral_theorem
  let y : Fin L → ℂ := star U *ᵥ γ
  have hStarU : (star U)ᴴ = U := star_star U
  have hQuad : star γ ⬝ᵥ (T *ᵥ γ) = ∑ i : Fin L, (hT.eigenvalues i : ℂ) * (star (y i) * y i) := by
    calc
      star γ ⬝ᵥ (T *ᵥ γ)
        = star γ ⬝ᵥ ((U * D * star U) *ᵥ γ) := by rw [hSpec]
      _ = star γ ⬝ᵥ (U *ᵥ (D *ᵥ (star U *ᵥ γ))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (star γ ᵥ* U) ⬝ᵥ (D *ᵥ y) := by rw [Matrix.dotProduct_mulVec]
      _ = star (star U *ᵥ γ) ⬝ᵥ (D *ᵥ y) := by rw [Matrix.star_mulVec, hStarU]
      _ = star y ⬝ᵥ (D *ᵥ y) := rfl
      _ = ∑ i : Fin L, (hT.eigenvalues i : ℂ) * (star (y i) * y i) := by
          simp only [dotProduct, D, mulVec_diagonal, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  have hRe : (star γ ⬝ᵥ (T *ᵥ γ)).re = ∑ i : Fin L, hT.eigenvalues i * ‖y i‖ ^ 2 := by
    rw [hQuad, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hNorm : star (y i) * y i = ((‖y i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hNorm, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hNormY : ∑ i : Fin L, ‖y i‖ ^ 2 = (L : ℝ) := by
    have hUnit : U * star U = 1 := Unitary.coe_mul_star_self hT.eigenvectorUnitary
    have hDotY : star y ⬝ᵥ y = (L : ℂ) := by
      calc
        star y ⬝ᵥ y
          = star (star U *ᵥ γ) ⬝ᵥ (star U *ᵥ γ) := rfl
        _ = (star γ ᵥ* U) ⬝ᵥ (star U *ᵥ γ) := by rw [Matrix.star_mulVec, hStarU]
        _ = star γ ⬝ᵥ (U *ᵥ (star U *ᵥ γ)) := by rw [← Matrix.dotProduct_mulVec]
        _ = star γ ⬝ᵥ ((U * star U) *ᵥ γ) := by rw [Matrix.mulVec_mulVec]
        _ = star γ ⬝ᵥ γ := by rw [hUnit, Matrix.one_mulVec]
        _ = (L : ℂ) := star_dotProduct_self_of_isUnimodular hγ
    have hDotRe : (star y ⬝ᵥ y).re = ∑ i : Fin L, ‖y i‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply]
      have hNorm : star (y i) * y i = ((‖y i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hNorm, Complex.ofReal_re]
    rw [← hDotRe, hDotY]
    simp
  calc
    (star γ ⬝ᵥ (T *ᵥ γ)).re
      = ∑ i : Fin L, hT.eigenvalues i * ‖y i‖ ^ 2 := hRe
    _ ≤ ∑ i : Fin L, maxEigenvalue hT * ‖y i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (eigenvalue_le_maxEigenvalue hT i) (sq_nonneg _)
    _ = maxEigenvalue hT * ∑ i : Fin L, ‖y i‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = (L : ℝ) * maxEigenvalue hT := by rw [hNormY, mul_comm]

/-- Variant of `quadForm_re_le_card_mul_maxEigenvalue` for $\mathbf{T}^{\mathsf{T}}$. -/
theorem quadForm_transpose_re_le_card_mul_maxEigenvalue {L : ℕ} [NeZero L]
    {T : Matrix (Fin L) (Fin L) ℂ} (hT : T.IsHermitian)
    {γ : Fin L → ℂ} (hγ : IsUnimodular γ) :
    (star γ ⬝ᵥ (Tᵀ *ᵥ γ)).re ≤ (L : ℝ) * maxEigenvalue hT := by
  have hEq : star γ ⬝ᵥ (Tᵀ *ᵥ γ) = star (star γ) ⬝ᵥ (T *ᵥ star γ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, transpose_apply, star_star]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hEq]
  exact quadForm_re_le_card_mul_maxEigenvalue hT hγ.star

/-- Cauchy–Schwarz / triangle-inequality upper bound on the linear cross-correlation term
(`eq:relax2`, line 1734): $2\,\mathrm{Re}\{\mathbf{q}^{\mathsf{H}}\boldsymbol{\gamma}\} \le
2\sum_{\ell=1}^L |q_\ell|$ for any unimodular $\boldsymbol{\gamma}$. -/
theorem crossTerm_re_le_two_sum_norm {L : ℕ}
    (q γ : Fin L → ℂ) (hγ : IsUnimodular γ) :
    2 * (star q ⬝ᵥ γ).re ≤ 2 * ∑ ℓ : Fin L, ‖q ℓ‖ := by
  have hLe : (star q ⬝ᵥ γ).re ≤ ∑ ℓ : Fin L, ‖q ℓ‖ := by
    calc
      (star q ⬝ᵥ γ).re ≤ ‖star q ⬝ᵥ γ‖ := Complex.re_le_norm _
      _ = ‖∑ ℓ : Fin L, star (q ℓ) * γ ℓ‖ := rfl
      _ ≤ ∑ ℓ : Fin L, ‖star (q ℓ) * γ ℓ‖ := norm_sum_le _ _
      _ = ∑ ℓ : Fin L, ‖q ℓ‖ := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [norm_mul, norm_star, hγ.norm_eq_one ℓ, mul_one]
  linarith

/-- Spectral upper bound on received power (`eq:upper_bound3`, `eq:relax2`): for any phase vector
$\boldsymbol{\theta} \in \mathbb{R}^L$ ($L \ge 1$),
$$P^{\mathrm{rx}}(\boldsymbol{\theta}) \le L\lambda_T^{\max} + w +
2\sum_{\ell=1}^L |q_\ell|.$$ -/
theorem receivedPower_le_spectral_bound {M₁ M₂ L : ℕ} [NeZero L]
    (B : Set ℝ) (hB : MeasurableSet B)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).IsHermitian)
    (hIntT : ∀ ℓ ℓ' : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (H ℓ' f)ᴴ).trace) B)
    (hIntW : IntegrableOn (fun f ↦ (receivedCovariance (HBar f) (G f)).trace.re) B)
    (hIntQ : ∀ ℓ : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (HBar f)ᴴ).trace) B)
    (θ : Fin L → ℝ) :
    let hT := isHermitian_irsCorrelationMatrix_of_mem B hB H G hG
    receivedPower B H HBar G θ ≤
      (L : ℝ) * maxEigenvalue hT + multipathPower B HBar G +
        2 * ∑ ℓ : Fin L, ‖crossCorrelationVector B H HBar G ℓ‖ := by
  intro hT
  rw [receivedPower_eq_ucqpObjective_transpose B hB H HBar G hG hIntT hIntW hIntQ θ,
    ucqpObjective_def]
  have h1 := quadForm_transpose_re_le_card_mul_maxEigenvalue hT (isUnimodular_phaseShiftVector θ)
  have h2 := crossTerm_re_le_two_sum_norm (crossCorrelationVector B H HBar G)
    (phaseShiftVector θ) (isUnimodular_phaseShiftVector θ)
  linarith

/-- The set of achievable received powers $\{P^{\mathrm{rx}}(\boldsymbol{\theta}) :
\boldsymbol{\theta} \in \mathbb{R}^L\}$ is bounded above for every $L \ge 0$. -/
theorem bddAbove_range_receivedPower {M₁ M₂ L : ℕ}
    (B : Set ℝ) (hB : MeasurableSet B)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).IsHermitian)
    (hIntT : ∀ ℓ ℓ' : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (H ℓ' f)ᴴ).trace) B)
    (hIntW : IntegrableOn (fun f ↦ (receivedCovariance (HBar f) (G f)).trace.re) B)
    (hIntQ : ∀ ℓ : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (HBar f)ᴴ).trace) B) :
    BddAbove (Set.range (receivedPower B H HBar G)) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine ⟨receivedPower B H HBar G default, ?_⟩
    rintro _ ⟨θ, rfl⟩
    have hEq : θ = default := Subsingleton.elim θ default
    rw [hEq]
  · have : NeZero L := ⟨hL.ne'⟩
    let hT := isHermitian_irsCorrelationMatrix_of_mem B hB H G hG
    refine ⟨(L : ℝ) * maxEigenvalue hT + multipathPower B HBar G +
      2 * ∑ ℓ : Fin L, ‖crossCorrelationVector B H HBar G ℓ‖, ?_⟩
    rintro _ ⟨θ, rfl⟩
    exact receivedPower_le_spectral_bound B hB H HBar G hG hIntT hIntW hIntQ θ

/-! ### Proposition 1 (`prop:1`, `eq:upper_bound`, `eq:upper_bound2`, `eq:upper_bound3`) -/

/-- Tangent-line concavity inequality for $x \mapsto \log(1 + x / N_0)$ at $\bar{x} \ge 0$:
$\log(1 + x / N_0) \le \log(1 + \bar{x} / N_0) + (x - \bar{x}) / (N_0 + \bar{x})$. -/
private theorem log_one_add_div_le_tangent {N₀ x xBar : ℝ}
    (hN₀ : 0 < N₀) (hx : 0 ≤ x) (hxBar : 0 ≤ xBar) :
    Real.log (1 + x / N₀) ≤ Real.log (1 + xBar / N₀) + (x - xBar) / (N₀ + xBar) := by
  have h1 : 0 < 1 + x / N₀ := by positivity
  have h2 : 0 < 1 + xBar / N₀ := by positivity
  have hRatio : (1 + x / N₀) / (1 + xBar / N₀) = (N₀ + x) / (N₀ + xBar) := by
    field_simp [hN₀.ne']
  have hLogSub :
      Real.log (1 + x / N₀) - Real.log (1 + xBar / N₀) =
        Real.log ((N₀ + x) / (N₀ + xBar)) := by
    rw [← Real.log_div h1.ne' h2.ne', hRatio]
  have hTan : Real.log ((N₀ + x) / (N₀ + xBar)) ≤ (x - xBar) / (N₀ + xBar) := by
    calc
      Real.log ((N₀ + x) / (N₀ + xBar))
        ≤ (N₀ + x) / (N₀ + xBar) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (x - xBar) / (N₀ + xBar) := by field_simp [(by linarith : N₀ + xBar ≠ 0)]; ring
  calc
    Real.log (1 + x / N₀)
      = Real.log (1 + xBar / N₀) + (Real.log (1 + x / N₀) - Real.log (1 + xBar / N₀)) := by ring
    _ = Real.log (1 + xBar / N₀) + Real.log ((N₀ + x) / (N₀ + xBar)) := by rw [hLogSub]
    _ ≤ Real.log (1 + xBar / N₀) + (x - xBar) / (N₀ + xBar) := add_le_add_right hTan _

/-- Proposition 1 (pointwise form, `eq:upper_bound` / line 1690): for any phase vector
$\boldsymbol{\theta} \in \mathbb{R}^L$ and rank bound $r_Q(f)$ satisfying
$\mathrm{rank}(\mathbf{Q}(f,\boldsymbol{\theta})) \le r_Q(f)$ on $\mathcal{B}$,
$$R(\boldsymbol{\theta}) \le \left(\sum_{m=1}^{M_2} B_m\right)
\log\left(1 + \frac{P^{\mathrm{rx}}(\boldsymbol{\theta})}{N_0 \sum_{m=1}^{M_2} B_m}\right).$$ -/
theorem proposition_1_rate_upper_bound {M₁ M₂ L : ℕ}
    (B : Set ℝ) (hB : MeasurableSet B) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).PosSemidef)
    (rQ : ℝ → ℕ)
    (hrQ : ∀ f ∈ B, ∀ θ' : Fin L → ℝ,
      (receivedCovariance (channelMatrix H HBar f θ') (G f)).rank ≤ rQ f)
    (θ : Fin L → ℝ)
    (hIntRate : IntegrableOn (fun f ↦
      Real.log ((1 + ((N₀ : ℂ)⁻¹ •
        receivedCovariance (channelMatrix H HBar f θ) (G f))).det.re)) B)
    (hIntRank : ∀ m : Fin M₂, IntegrableOn (fun f ↦ if m.val + 1 ≤ rQ f then (1 : ℝ) else 0) B)
    (hIntPow : IntegrableOn (fun f ↦
      (receivedCovariance (channelMatrix H HBar f θ) (G f)).trace.re) B) :
    let S_B : ℝ := ∑ m : Fin M₂, rankModeMeasure B rQ (m.val + 1)
    achievableRate B N₀ H HBar G θ ≤
      S_B * Real.log (1 + receivedPower B H HBar G θ / (N₀ * S_B)) := by
  intro S_B
  have hSBNonneg : 0 ≤ S_B := Finset.sum_nonneg fun m _ ↦ rankModeMeasure_nonneg B rQ (m.val + 1)
  rcases eq_or_lt_of_le hSBNonneg with hSBZero | hSBPos
  · rw [← hSBZero, zero_mul, achievableRate_def]
    rcases Nat.eq_zero_or_pos M₂ with rfl | hM₂
    · have hZero : ∀ f : ℝ,
          Real.log ((1 + ((N₀ : ℂ)⁻¹ •
            receivedCovariance (channelMatrix H HBar f θ) (G f))).det.re) = 0 := by
        intro f
        have hMat : (1 + ((N₀ : ℂ)⁻¹ •
            receivedCovariance (channelMatrix H HBar f θ) (G f))) = 1 :=
          Subsingleton.elim _ _
        simp [hMat]
      simp
    · let m₀ : Fin M₂ := ⟨0, hM₂⟩
      have hBm₀Le : rankModeMeasure B rQ 1 ≤ S_B := by
        simpa [S_B, m₀] using
          (Finset.single_le_sum (fun m _ ↦ rankModeMeasure_nonneg B rQ (m.val + 1))
            (Finset.mem_univ m₀))
      have hBm₀Zero : rankModeMeasure B rQ 1 = 0 :=
        le_antisymm (hBm₀Le.trans hSBZero.symm.le) (rankModeMeasure_nonneg B rQ 1)
      have hAeZero :
          (fun f : ℝ ↦ if 1 ≤ rQ f then (1 : ℝ) else 0) =ᵐ[volume.restrict B] 0 := by
        rw [← MeasureTheory.integral_eq_zero_iff_of_nonneg]
        · exact hBm₀Zero
        · intro f
          dsimp
          split_ifs <;> norm_num
        · exact hIntRank m₀
      have hRateAe :
          (fun f : ℝ ↦ Real.log ((1 + ((N₀ : ℂ)⁻¹ •
            receivedCovariance (channelMatrix H HBar f θ) (G f))).det.re)) =ᵐ[volume.restrict B]
            0 := by
        filter_upwards [hAeZero, ae_restrict_mem hB] with f hf hfB
        simp only [Pi.zero_apply] at hf
        have hNotLe : ¬ (1 ≤ rQ f) := by
          intro hle
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))] at hf
          exact one_ne_zero hf
        have hrZero : rQ f = 0 := by omega
        have hQ : (receivedCovariance (channelMatrix H HBar f θ) (G f)).PosSemidef :=
          posSemidef_receivedCovariance _ (hG f hfB)
        have hRankZero : (receivedCovariance (channelMatrix H HBar f θ) (G f)).rank = 0 :=
          Nat.eq_zero_of_le_zero ((hrQ f hfB θ).trans hrZero.le)
        have hCardZero :
            (Finset.univ.filter fun i : Fin M₂ ↦ hQ.1.eigenvalues i ≠ 0).card = 0 := by
          rw [card_nonzero_eigenvalues_eq_rank hQ, hRankZero]
        have hEigZero : ∀ i : Fin M₂, hQ.1.eigenvalues i = 0 := by
          intro i
          by_contra hne
          have hMem : i ∈ Finset.univ.filter fun j : Fin M₂ ↦ hQ.1.eigenvalues j ≠ 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          have hPos := Finset.card_pos.mpr ⟨i, hMem⟩
          omega
        simp only [Pi.zero_apply]
        rw [det_one_add_inv_smul_eq_prod_eigenvalues hQ N₀]
        simp [hEigZero]
      rw [integral_congr_ae hRateAe]
      simp
  · let P : ℝ := receivedPower B H HBar G θ
    let xBar : ℝ := P / S_B
    have hPNonneg : 0 ≤ P := receivedPower_nonneg B H HBar G θ hG
    have hxBarNonneg : 0 ≤ xBar := div_nonneg hPNonneg hSBPos.le
    let c₁ : ℝ := Real.log (1 + xBar / N₀) - xBar / (N₀ + xBar)
    let c₂ : ℝ := (N₀ + xBar)⁻¹
    let rhs : ℝ → ℝ := fun f ↦
      (∑ m : Fin M₂, if m.val + 1 ≤ rQ f then (1 : ℝ) else 0) * c₁ +
        (receivedCovariance (channelMatrix H HBar f θ) (G f)).trace.re * c₂
    have hPointLe :
        ∀ f ∈ B,
          Real.log ((1 + ((N₀ : ℂ)⁻¹ •
            receivedCovariance (channelMatrix H HBar f θ) (G f))).det.re) ≤ rhs f := by
      intro f hfB
      let Q := receivedCovariance (channelMatrix H HBar f θ) (G f)
      have hQ : Q.PosSemidef := posSemidef_receivedCovariance _ (hG f hfB)
      obtain ⟨hLamNonneg, hSumLam, hLogDet⟩ :=
        log_det_one_add_inv_smul_eq_sum_modes hQ hN₀ (hrQ f hfB θ)
      let lam : Fin M₂ → ℝ := fun m ↦ hQ.1.eigenvalues₀ (m.cast (Fintype.card_fin M₂).symm)
      let S : Finset (Fin M₂) := Finset.univ.filter (fun m : Fin M₂ ↦ m.val + 1 ≤ rQ f)
      have hCardS :
          (S.card : ℝ) = ∑ m : Fin M₂, if m.val + 1 ≤ rQ f then (1 : ℝ) else 0 := by
        simp [S, Finset.sum_boole]
      calc
        Real.log ((1 + ((N₀ : ℂ)⁻¹ • Q)).det.re)
          = ∑ m ∈ S, Real.log (1 + lam m / N₀) := hLogDet
        _ ≤ ∑ m ∈ S, (Real.log (1 + xBar / N₀) + (lam m - xBar) / (N₀ + xBar)) :=
            Finset.sum_le_sum fun m _ ↦
              log_one_add_div_le_tangent hN₀ (hLamNonneg m) hxBarNonneg
        _ = (S.card : ℝ) * c₁ + (∑ m ∈ S, lam m) * c₂ := by
            simp only [c₁, c₂, div_eq_mul_inv, sub_mul, Finset.sum_add_distrib,
              Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
            ring
        _ = rhs f := by rw [hCardS, hSumLam]
    have hRhsInt : IntegrableOn rhs B :=
      ((integrable_finsetSum Finset.univ fun m _ ↦ hIntRank m).mul_const c₁).add
        (hIntPow.mul_const c₂)
    have hIntMono := setIntegral_mono_on hIntRate hRhsInt hB hPointLe
    have hRhsEq : (∫ f in B, rhs f) = S_B * Real.log (1 + P / (N₀ * S_B)) := by
      simp only [rhs]
      rw [integral_add
          ((integrable_finsetSum Finset.univ fun m _ ↦ hIntRank m).mul_const c₁)
          (hIntPow.mul_const c₂),
        integral_mul_const, integral_mul_const,
        integral_finsetSum Finset.univ fun m _ ↦ hIntRank m]
      have hSBxBar : S_B * xBar = P := mul_div_cancel₀ P hSBPos.ne'
      have hDiv : P / (N₀ * S_B) = xBar / N₀ := by
        simp only [xBar]
        field_simp [hN₀.ne', hSBPos.ne']
      calc
        S_B * c₁ + P * c₂
          = S_B * Real.log (1 + xBar / N₀) - (S_B * xBar) * (N₀ + xBar)⁻¹ + P * (N₀ + xBar)⁻¹ := by
              simp only [c₁, c₂, div_eq_mul_inv]
              ring
        _ = S_B * Real.log (1 + P / (N₀ * S_B)) := by rw [hSBxBar, hDiv]; ring
    rw [achievableRate_def]
    exact hIntMono.trans_eq hRhsEq

/-- Equivalence between maximizing $P^{\mathrm{rx}}(\boldsymbol{\theta})$ over phases
$\boldsymbol{\theta} \in \mathbb{R}^L$ and maximizing the UCQP objective with
$\mathbf{T}^{\mathsf{T}}$ over unimodular $\boldsymbol{\gamma} \in \mathbb{C}^L$ (`eq:UCQP`,
`eq:UCQP_app`). -/
theorem iSup_receivedPower_eq_iSup_ucqpObjective_transpose {M₁ M₂ L : ℕ}
    (B : Set ℝ) (hB : MeasurableSet B)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).IsHermitian)
    (hIntT : ∀ ℓ ℓ' : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (H ℓ' f)ᴴ).trace) B)
    (hIntW : IntegrableOn (fun f ↦ (receivedCovariance (HBar f) (G f)).trace.re) B)
    (hIntQ : ∀ ℓ : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (HBar f)ᴴ).trace) B) :
    (⨆ θ : Fin L → ℝ, receivedPower B H HBar G θ) =
      ⨆ γ : {γ : Fin L → ℂ // IsUnimodular γ},
        ucqpObjective (irsCorrelationMatrix B H G)ᵀ (multipathPower B HBar G)
          (crossCorrelationVector B H HBar G) γ.1 := by
  have : Nonempty {γ : Fin L → ℂ // IsUnimodular γ} :=
    ⟨⟨phaseShiftVector default, isUnimodular_phaseShiftVector default⟩⟩
  have hBddPow := bddAbove_range_receivedPower B hB H HBar G hG hIntT hIntW hIntQ
  have hBddUcqp :
      BddAbove (Set.range fun γ : {γ : Fin L → ℂ // IsUnimodular γ} ↦
        ucqpObjective (irsCorrelationMatrix B H G)ᵀ (multipathPower B HBar G)
          (crossCorrelationVector B H HBar G) γ.1) := by
    obtain ⟨M, hM⟩ := hBddPow
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨γ, hγ⟩, rfl⟩
    obtain ⟨θ, rfl⟩ := exists_phaseShiftVector_of_isUnimodular hγ
    dsimp only
    rw [← receivedPower_eq_ucqpObjective_transpose B hB H HBar G hG hIntT hIntW hIntQ θ]
    exact hM ⟨θ, rfl⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun θ ↦ ?_
    rw [receivedPower_eq_ucqpObjective_transpose B hB H HBar G hG hIntT hIntW hIntQ θ]
    exact le_ciSup hBddUcqp ⟨phaseShiftVector θ, isUnimodular_phaseShiftVector θ⟩
  · refine ciSup_le fun ⟨γ, hγ⟩ ↦ ?_
    obtain ⟨θ, rfl⟩ := exists_phaseShiftVector_of_isUnimodular hγ
    rw [← receivedPower_eq_ucqpObjective_transpose B hB H HBar G hG hIntT hIntW hIntQ θ]
    exact le_ciSup hBddPow θ

/-- Spectral upper bound on the supremum of the UCQP objective over unimodular vectors (`eq:relax`,
`eq:relax2`). -/
theorem iSup_ucqpObjective_transpose_le_spectral_bound {L : ℕ} [NeZero L]
    {T : Matrix (Fin L) (Fin L) ℂ} (hT : T.IsHermitian) (w : ℝ) (q : Fin L → ℂ) :
    (⨆ γ : {γ : Fin L → ℂ // IsUnimodular γ}, ucqpObjective Tᵀ w q γ.1) ≤
      (L : ℝ) * maxEigenvalue hT + w + 2 * ∑ ℓ : Fin L, ‖q ℓ‖ := by
  have : Nonempty {γ : Fin L → ℂ // IsUnimodular γ} :=
    ⟨⟨phaseShiftVector default, isUnimodular_phaseShiftVector default⟩⟩
  refine ciSup_le fun ⟨γ, hγ⟩ ↦ ?_
  rw [ucqpObjective_def]
  have h1 := quadForm_transpose_re_le_card_mul_maxEigenvalue hT hγ
  have h2 := crossTerm_re_le_two_sum_norm q γ hγ
  linarith

/-- Proposition 1 (supremum chain, `eq:upper_bound`, `eq:upper_bound2`, `eq:upper_bound3`, lines
696–701):
$$\sup_{\boldsymbol{\theta}} R(\boldsymbol{\theta}) \le
\left(\sum_{m=1}^{M_2} B_m\right)
\log\left(1 + \frac{\sup_{\boldsymbol{\theta}} P^{\mathrm{rx}}(\boldsymbol{\theta})}
{N_0 \sum_{m=1}^{M_2} B_m}\right) \le
\left(\sum_{m=1}^{M_2} B_m\right)
\log\left(1 + \frac{L\lambda_T^{\max} + w + 2\sum_{\ell=1}^L |q_\ell|}
{N_0 \sum_{m=1}^{M_2} B_m}\right).$$ -/
theorem proposition_1_iSup_rate_upper_bound {M₁ M₂ L : ℕ} [NeZero L]
    (B : Set ℝ) (hB : MeasurableSet B) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).PosSemidef)
    (rQ : ℝ → ℕ)
    (hrQ : ∀ f ∈ B, ∀ θ' : Fin L → ℝ,
      (receivedCovariance (channelMatrix H HBar f θ') (G f)).rank ≤ rQ f)
    (hIntRate : ∀ θ : Fin L → ℝ, IntegrableOn (fun f ↦
      Real.log ((1 + ((N₀ : ℂ)⁻¹ •
        receivedCovariance (channelMatrix H HBar f θ) (G f))).det.re)) B)
    (hIntRank : ∀ m : Fin M₂, IntegrableOn (fun f ↦ if m.val + 1 ≤ rQ f then (1 : ℝ) else 0) B)
    (hIntPow : ∀ θ : Fin L → ℝ, IntegrableOn (fun f ↦
      (receivedCovariance (channelMatrix H HBar f θ) (G f)).trace.re) B)
    (hIntT : ∀ ℓ ℓ' : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (H ℓ' f)ᴴ).trace) B)
    (hIntW : IntegrableOn (fun f ↦ (receivedCovariance (HBar f) (G f)).trace.re) B)
    (hIntQ : ∀ ℓ : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (HBar f)ᴴ).trace) B) :
    let S_B : ℝ := ∑ m : Fin M₂, rankModeMeasure B rQ (m.val + 1)
    let hT := isHermitian_irsCorrelationMatrix_of_mem B hB H G fun f hf ↦ (hG f hf).1
    (⨆ θ : Fin L → ℝ, achievableRate B N₀ H HBar G θ) ≤
      S_B * Real.log (1 + (⨆ θ : Fin L → ℝ, receivedPower B H HBar G θ) / (N₀ * S_B)) ∧
    S_B * Real.log (1 + (⨆ θ : Fin L → ℝ, receivedPower B H HBar G θ) / (N₀ * S_B)) ≤
      S_B * Real.log (1 + ((L : ℝ) * maxEigenvalue hT + multipathPower B HBar G +
        2 * ∑ ℓ : Fin L, ‖crossCorrelationVector B H HBar G ℓ‖) / (N₀ * S_B)) := by
  intro S_B hT
  have hGHerm : ∀ f ∈ B, (G f).IsHermitian := fun f hf ↦ (hG f hf).1
  have hBddPow := bddAbove_range_receivedPower B hB H HBar G hGHerm hIntT hIntW hIntQ
  have hSBNonneg : 0 ≤ S_B := Finset.sum_nonneg fun m _ ↦ rankModeMeasure_nonneg B rQ (m.val + 1)
  have hMono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      S_B * Real.log (1 + x / (N₀ * S_B)) ≤ S_B * Real.log (1 + y / (N₀ * S_B)) := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hSBNonneg with hSBZero | hSBPos
    · simp [← hSBZero]
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hSBPos.le
      · have : 0 ≤ x / (N₀ * S_B) := div_nonneg hx (mul_nonneg hN₀.le hSBPos.le)
        linarith
      · exact add_le_add_right (div_le_div_of_nonneg_right hxy (mul_nonneg hN₀.le hSBPos.le)) 1
  refine ⟨?_, ?_⟩
  · refine ciSup_le fun θ ↦ ?_
    have hPt := proposition_1_rate_upper_bound B hB hN₀ H HBar G hG rQ hrQ θ
      (hIntRate θ) hIntRank (hIntPow θ)
    have hPowLe : receivedPower B H HBar G θ ≤ ⨆ θ' : Fin L → ℝ, receivedPower B H HBar G θ' :=
      le_ciSup hBddPow θ
    exact hPt.trans (hMono (receivedPower_nonneg B H HBar G θ hG) hPowLe)
  · have hSupLe :
        (⨆ θ : Fin L → ℝ, receivedPower B H HBar G θ) ≤
          (L : ℝ) * maxEigenvalue hT + multipathPower B HBar G +
            2 * ∑ ℓ : Fin L, ‖crossCorrelationVector B H HBar G ℓ‖ := by
      rw [iSup_receivedPower_eq_iSup_ucqpObjective_transpose B hB H HBar G hGHerm hIntT hIntW hIntQ]
      exact iSup_ucqpObjective_transpose_le_spectral_bound hT _ _
    have hSupNonneg : 0 ≤ ⨆ θ : Fin L → ℝ, receivedPower B H HBar G θ :=
      (receivedPower_nonneg B H HBar G default hG).trans (le_ciSup hBddPow default)
    exact hMono hSupNonneg hSupLe

/-! ### Rank-1 Corollary (`eq:upper_bound_rank1`, lines 716–721 & 1693–1695) -/

/-- When $M_2 \ge 1$ and $r_Q(f) = 1$, all higher-mode bandwidth measures $B_m$ ($m \ge 2$) vanish
so $\sum_{m=1}^{M_2} B_m = B_1$. -/
theorem sum_rankModeMeasure_rank1 {M₂ : ℕ} [NeZero M₂] (B : Set ℝ) (hB : MeasurableSet B) :
    (∑ m : Fin M₂, rankModeMeasure B (fun _ ↦ 1) (m.val + 1)) =
      rankModeMeasure B (fun _ ↦ 1) 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M₂)
  rw [Fin.sum_univ_succ]
  have hTail :
      ∑ i : Fin n, rankModeMeasure B (fun _ ↦ 1) ((i : ℕ) + 1 + 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact rankModeMeasure_eq_zero_of_lt (fun _ _ ↦ by simp) hB
  simp [hTail]

/-- Corollary (`eq:upper_bound_rank1`, lines 716–721): when $M_2 \ge 1$ and $\mathbf{G}(f)$ has rank
at most $1$ on $\mathcal{B}$, $\mathbf{Q}(f,\boldsymbol{\theta})$ also has rank at most $1$ and
Proposition 1 reduces to
$$R(\boldsymbol{\theta}) \le B_1 \log\left(1 + \frac{P^{\mathrm{rx}}(\boldsymbol{\theta})}
{N_0 B_1}\right)$$
with $B_1 = \int_{\mathcal{B}} \mathbf{1}\{1 \le 1\}\,\mathrm{d}f$. -/
theorem corollary_rank1_rate_upper_bound {M₁ M₂ L : ℕ} [NeZero M₂]
    (B : Set ℝ) (hB : MeasurableSet B) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).PosSemidef)
    (hGRank : ∀ f ∈ B, (G f).rank ≤ 1)
    (θ : Fin L → ℝ)
    (hIntRate : IntegrableOn (fun f ↦
      Real.log ((1 + ((N₀ : ℂ)⁻¹ •
        receivedCovariance (channelMatrix H HBar f θ) (G f))).det.re)) B)
    (hIntOne : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) B)
    (hIntPow : IntegrableOn (fun f ↦
      (receivedCovariance (channelMatrix H HBar f θ) (G f)).trace.re) B) :
    let B₁ : ℝ := rankModeMeasure B (fun _ ↦ 1) 1
    achievableRate B N₀ H HBar G θ ≤
      B₁ * Real.log (1 + receivedPower B H HBar G θ / (N₀ * B₁)) := by
  intro B₁
  have hrQ : ∀ f ∈ B, ∀ θ' : Fin L → ℝ,
      (receivedCovariance (channelMatrix H HBar f θ') (G f)).rank ≤ 1 := by
    intro f hf θ'
    exact (rank_receivedCovariance_le _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (hGRank f hf)))
  have hIntRank : ∀ m : Fin M₂,
      IntegrableOn (fun f : ℝ ↦ if m.val + 1 ≤ (1 : ℕ) then (1 : ℝ) else 0) B := by
    intro m
    by_cases hm : m.val = 0
    · simpa [hm] using hIntOne
    · have hZero : (fun f : ℝ ↦ if m.val + 1 ≤ (1 : ℕ) then (1 : ℝ) else 0) = 0 := by
        ext f
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
        rfl
      rw [hZero]
      exact integrableOn_zero
  have hMain := proposition_1_rate_upper_bound B hB hN₀ H HBar G hG (fun _ ↦ 1) hrQ θ
    hIntRate hIntRank hIntPow
  simpa [B₁, sum_rankModeMeasure_rank1 B hB] using hMain

/-! ### Proposition 2 (`prop:1bis`, `eq:rank_bound`, lines 727–739 & 1751–1771) -/

/-- Proposition 2 (`prop:1bis`, `eq:rank_bound`, lines 727–739 & 1751–1771): when each IRS path
matrix factors as $\mathbf{H}_\ell(f) = \mathbf{v}_\ell(f)\mathbf{w}_\ell(f)^{\mathsf{T}}$, the
rank of $\mathbf{Q}(f,\boldsymbol{\theta})$ is bounded uniformly in $\boldsymbol{\theta}$ by
$$\min\big\{M_2, \mathrm{rank}(\mathbf{G}(f)), \min\{L, \mathrm{rank}(\mathbf{V}(f)),
\mathrm{rank}(\mathbf{W}(f))\} + \mathrm{rank}(\bar{\mathbf{H}}(f))\big\}.$$ -/
theorem proposition_2_rank_bound {M₁ M₂ L : ℕ}
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (v : Fin L → ℝ → Fin M₂ → ℂ)
    (w : Fin L → ℝ → Fin M₁ → ℂ)
    (f : ℝ) (hH : ∀ ℓ : Fin L, H ℓ f = Matrix.vecMulVec (v ℓ f) (w ℓ f))
    (θ : Fin L → ℝ) :
    let V : Matrix (Fin M₂) (Fin L) ℂ := Matrix.of (fun j ℓ ↦ v ℓ f j)
    let W : Matrix (Fin M₁) (Fin L) ℂ := Matrix.of (fun i ℓ ↦ w ℓ f i)
    (receivedCovariance (channelMatrix H HBar f θ) (G f)).rank ≤
      min M₂ (min (G f).rank (min L (min V.rank W.rank) + (HBar f).rank)) := by
  intro V W
  let c : Fin L → ℂ := fun ℓ ↦ Complex.exp (Complex.I * (θ ℓ : ℂ))
  have hSumFac :
      (∑ ℓ : Fin L, c ℓ • H ℓ f) = V * Matrix.diagonal c * Wᵀ := by
    have hH' : ∀ ℓ : Fin L, c ℓ • H ℓ f = c ℓ • Matrix.vecMulVec (v ℓ f) (w ℓ f) :=
      fun ℓ ↦ by rw [hH ℓ]
    simp_rw [hH']
    exact sum_smul_vecMulVec_eq_mul_diagonal_mul_transpose c (fun ℓ ↦ v ℓ f) (fun ℓ ↦ w ℓ f)
  have hProdRankLeL : (V * Matrix.diagonal c * Wᵀ).rank ≤ L :=
    (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height _))
  have hProdRankLeV : (V * Matrix.diagonal c * Wᵀ).rank ≤ V.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
  have hProdRankLeW : (V * Matrix.diagonal c * Wᵀ).rank ≤ W.rank :=
    (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_transpose W).le
  have hChanRank :
      (channelMatrix H HBar f θ).rank ≤ min L (min V.rank W.rank) + (HBar f).rank := by
    rw [channelMatrix_eq_sum]
    change (∑ ℓ : Fin L, c ℓ • H ℓ f + HBar f).rank ≤ _
    rw [hSumFac]
    have hAdd := Matrix.rank_add_le (V * Matrix.diagonal c * Wᵀ) (HBar f)
    omega
  have hCovRank := rank_receivedCovariance_le (channelMatrix H HBar f θ) (G f)
  omega

/-- Simplified Proposition 2 rank bound when $M_2 \le L$ (line 737), dropping the redundant
$\min\{L, \cdot\}$ term. -/
theorem proposition_2_rank_bound_of_le {M₁ M₂ L : ℕ} (hML : M₂ ≤ L)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (v : Fin L → ℝ → Fin M₂ → ℂ)
    (w : Fin L → ℝ → Fin M₁ → ℂ)
    (f : ℝ) (hH : ∀ ℓ : Fin L, H ℓ f = Matrix.vecMulVec (v ℓ f) (w ℓ f))
    (θ : Fin L → ℝ) :
    let V : Matrix (Fin M₂) (Fin L) ℂ := Matrix.of (fun j ℓ ↦ v ℓ f j)
    let W : Matrix (Fin M₁) (Fin L) ℂ := Matrix.of (fun i ℓ ↦ w ℓ f i)
    (receivedCovariance (channelMatrix H HBar f θ) (G f)).rank ≤
      min M₂ (min (G f).rank (min V.rank W.rank + (HBar f).rank)) := by
  intro V W
  have hBase :
      (receivedCovariance (channelMatrix H HBar f θ) (G f)).rank ≤
        min M₂ (min (G f).rank (min L (min V.rank W.rank) + (HBar f).rank)) :=
    proposition_2_rank_bound H HBar G v w f hH θ
  omega

/-- Specialization of Proposition 2 to the physical THz IRS channel matrices `irsPathMatrix`. -/
theorem proposition_2_irsPathMatrix_rank_bound {M₁ M₂ L : ℕ}
    (α₁ : Fin M₁ → Fin L → ℂ) (α₂ : Fin M₂ → Fin L → ℂ) (ζTilde : ℝ → ℂ) (κ : ℝ → ℝ) (c : ℝ)
    (A₁ : Fin M₁ → Fin L → ℝ) (A₂ : Fin M₂ → Fin L → ℝ)
    (d₁ : Fin M₁ → Fin L → ℝ) (d₂ : Fin M₂ → Fin L → ℝ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (f : ℝ) (hA₁ : ∀ ℓ : Fin L, ∀ i : Fin M₁, 0 ≤ A₁ i ℓ)
    (θ : Fin L → ℝ) :
    let V : Matrix (Fin M₂) (Fin L) ℂ :=
      Matrix.of (fun j ℓ ↦ irsReceiveVector α₂ ζTilde κ c A₂ d₂ ℓ f j)
    let W : Matrix (Fin M₁) (Fin L) ℂ :=
      Matrix.of (fun i ℓ ↦ irsTransmitVector α₁ κ c A₁ d₁ ℓ f i)
    (receivedCovariance
      (channelMatrix (irsPathMatrix α₁ α₂ ζTilde κ c A₁ A₂ d₁ d₂) HBar f θ) (G f)).rank ≤
      min M₂ (min (G f).rank (min L (min V.rank W.rank) + (HBar f).rank)) :=
  proposition_2_rank_bound (irsPathMatrix α₁ α₂ ζTilde κ c A₁ A₂ d₁ d₂) HBar G
    (irsReceiveVector α₂ ζTilde κ c A₂ d₂) (irsTransmitVector α₁ κ c A₁ d₁) f
    (fun ℓ ↦ irsPathMatrix_eq_vecMulVec α₁ α₂ ζTilde κ c A₁ A₂ d₁ d₂ ℓ f (hA₁ ℓ)) θ

/-! ### Remark 2: Low-SNR First-Order Rate Bound (lines 745–750) -/

/-- Helper lemma: second-order Taylor lower bound $\eta - \eta^2 / 2 \le \log(1 + \eta)$ for all
$\eta \ge 0$. -/
private theorem sub_sq_div_two_le_log_one_add {η : ℝ} (hη : 0 ≤ η) :
    η - η ^ 2 / 2 ≤ Real.log (1 + η) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hCont : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    refine Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht
    simp only [Set.mem_compl_singleton_iff]
    linarith
  have hHasDeriv : ∀ t > (0 : ℝ), HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t htPos
    have hLog : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      simpa using h1.log (by linarith)
    have hPoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      have hSq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_id t).fun_pow 2
      have hHalf : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert hSq.div_const 2 using 1
        ring
      exact (hasDerivAt_id t).fun_sub hHalf
    convert hLog.sub hPoly using 1
    field_simp [(by linarith : 1 + t ≠ 0)]
    ring
  have hDiff : DifferentiableOn ℝ g (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    intro t ht
    exact (hHasDeriv t ht).differentiableAt.differentiableWithinAt
  have hDerivNonneg : ∀ t ∈ interior (Set.Ici 0), 0 ≤ deriv g t := by
    rw [interior_Ici]
    intro t ht
    have htPos : 0 < t := ht
    rw [(hHasDeriv t htPos).deriv]
    positivity
  have hMono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hCont hDiff hDerivNonneg
  have h0Le : g 0 ≤ g η := hMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hη) hη
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0Le
  dsimp [g] at h0Le
  linarith

/-- Remark 2 (lines 745–750): for received SNR $\eta = P^{\mathrm{rx}}(\boldsymbol{\theta}) /
(B_1 N_0) \ge 0$ ($B_1 > 0, N_0 > 0$), the leading-order rate proxy $B_1 \log(1 + \eta)$ satisfies
$B_1 \log(1 + \eta) \le P^{\mathrm{rx}}(\boldsymbol{\theta}) / N_0$ with quadratic remainder bound
$|B_1 \log(1 + \eta) - P^{\mathrm{rx}}(\boldsymbol{\theta}) / N_0| \le B_1 \eta^2 / 2$. -/
theorem remark_2_low_snr_rate_bound {M₁ M₂ L : ℕ}
    (B : Set ℝ) {B₁ N₀ : ℝ} (hB₁ : 0 < B₁) (hN₀ : 0 < N₀)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).PosSemidef)
    (θ : Fin L → ℝ) :
    let η : ℝ := receivedPower B H HBar G θ / (B₁ * N₀)
    0 ≤ η ∧
      B₁ * Real.log (1 + η) ≤ receivedPower B H HBar G θ / N₀ ∧
      |B₁ * Real.log (1 + η) - receivedPower B H HBar G θ / N₀| ≤ B₁ * η ^ 2 / 2 := by
  intro η
  have hPowNonneg : 0 ≤ receivedPower B H HBar G θ := receivedPower_nonneg B H HBar G θ hG
  have hEtaNonneg : 0 ≤ η := div_nonneg hPowNonneg (mul_nonneg hB₁.le hN₀.le)
  have hB1Eta : B₁ * η = receivedPower B H HBar G θ / N₀ := by
    simp only [η]
    field_simp [hB₁.ne', hN₀.ne']
  have hLogUpper : Real.log (1 + η) ≤ η := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + η)
    linarith
  have hLogLower : η - η ^ 2 / 2 ≤ Real.log (1 + η) := sub_sq_div_two_le_log_one_add hEtaNonneg
  have hRateUpper : B₁ * Real.log (1 + η) ≤ receivedPower B H HBar G θ / N₀ := by
    rw [← hB1Eta]
    exact mul_le_mul_of_nonneg_left hLogUpper hB₁.le
  refine ⟨hEtaNonneg, hRateUpper, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hRateUpper), neg_sub, ← hB1Eta]
  nlinarith

end Papers.arxiv_2401_05164
