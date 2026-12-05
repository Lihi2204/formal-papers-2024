module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Miniguano-Trujillo, John W.
   Pearson, Benjamin D. Goddard, "Efficient nonlocal linear image denoising: Bilevel
   optimization with Nonequispaced Fast Fourier Transform and matrix-free preconditioning",
   arXiv:2407.06834 (v2), https://arxiv.org/abs/2407.06834v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06834.DensePreconditioning

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Asymptotic Kernel Limits, Uniform Spectral Bounds, and Preconditioning Comparison

Formalization of Section 4.3.3 (`\label{sec:Initial_Comparison}`, `ex_article.tex:1753–1830`) of
Miniguano-Trujillo, Pearson, and Goddard (`arXiv:2407.06834v2`), under standard Lean axioms:
uniform `[0, 1]`-kernel spectral and condition-number bounds, $\sigma \to \infty$ and
$\sigma \to 0^+$ matrix limits, the $A_{2, \sigma \to 0}$ kernel multiplicity formula and
counterexample witness, and a joint non-vacuity witness on `completeGraphKernel 2`.

## Main declarations

* `Papers.arxiv_2407_06834.laplacianMatrix_posSemidef_of_nonneg`,
  `Papers.arxiv_2407_06834.card_smul_sub_laplacianMatrix_posSemidef`,
  `Papers.arxiv_2407_06834.maxEig_laplacian_le_card`,
  `Papers.arxiv_2407_06834.maxEig_nonlocalSystemMatrix_le`,
  `Papers.arxiv_2407_06834.spectralRadius_laplacian_le_card`,
  `Papers.arxiv_2407_06834.spectralRadius_nonlocalSystemMatrix_le`,
  `Papers.arxiv_2407_06834.condNumber_nonlocalSystemMatrix_le`
* `Papers.arxiv_2407_06834.anovaScalar`, `Papers.arxiv_2407_06834.anovaScalar_tendsto_atTop`,
  `Papers.arxiv_2407_06834.anovaScalar_tendsto_zero`,
  `Papers.arxiv_2407_06834.discreteAnovaAffinity`,
  `Papers.arxiv_2407_06834.discreteAnovaZeroLimit`,
  `Papers.arxiv_2407_06834.discreteAnovaZeroLimit_entry_bounds`,
  `Papers.arxiv_2407_06834.anovaLimitInfty`, `Papers.arxiv_2407_06834.anovaLimitZeroOne`,
  `Papers.arxiv_2407_06834.anovaLimitZeroTwo`,
  `Papers.arxiv_2407_06834.nonlocalSystem_discreteAnova_tendsto_atTop`,
  `Papers.arxiv_2407_06834.nonlocalSystem_discreteAnova_tendsto_zero`,
  `Papers.arxiv_2407_06834.nonlocalSystem_discreteAnova_tendsto_zero_one`
* `Papers.arxiv_2407_06834.isHermitian_anovaLimitZeroOne`,
  `Papers.arxiv_2407_06834.anovaLimitZeroOne_spectrum`,
  `Papers.arxiv_2407_06834.anovaLimitInfty_eigenspace`,
  `Papers.arxiv_2407_06834.anovaLimitInfty_eq_nonlocalSystem_completeGraph`,
  `Papers.arxiv_2407_06834.spectrum_jacobiPrecond_anovaLimitInfty`,
  `Papers.arxiv_2407_06834.isolatedNodeCount`, `Papers.arxiv_2407_06834.nontrivialCompCount`,
  `Papers.arxiv_2407_06834.isolated_iff_etaVec_eq_zero`,
  `Papers.arxiv_2407_06834.jacobiPrecond_anovaLimitZeroTwo_isolated`,
  `Papers.arxiv_2407_06834.finrank_ker_anovaLimitZeroTwo_sub_lam`,
  `Papers.arxiv_2407_06834.anovaLimitZeroTwo_multiplicity_ne_add_one_witness`,
  `Papers.arxiv_2407_06834.preconditioning_completeGraph_witness`

## Source correspondence

* `\label{sec:Initial_Comparison}` (`ex_article.tex:1753–1830`): all declarations listed above.

## Formalization Notes

* In `ex_article.tex:1821–1822`, for $\mathbf{E}$ with $d_1$
  isolated nodes and $d_2$ connected components of size $\ge 2$, the text writes multiplicity
  $d_1 + d_2 + 1$ for $\lambda$ in $A_{2, \sigma \to 0}$; the exact multiplicity is $d_1 + d_2$
  (`finrank_ker_anovaLimitZeroTwo_sub_lam`, `anovaLimitZeroTwo_multiplicity_ne_add_one_witness`;
  see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2407_06834

open scoped Matrix Finset

section UniformSpectralBounds

private lemma isHermitian_laplacianMatrix_of_isSymm {m : ℕ}
    {Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSymm : Γ.IsSymm) :
    (laplacianMatrix Γ).IsHermitian := by
  change (laplacianMatrix Γ)ᵀ = laplacianMatrix Γ
  ext i j; simp only [Matrix.transpose_apply, laplacianMatrix_apply, hSymm.apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma laplacianMatrix_mulVec_apply {m : ℕ}
    (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (laplacianMatrix Γ *ᵥ x) i = ∑ j : Fin (m + 1), Γ i j * (x i - x j) := by
  simp only [Matrix.mulVec, dotProduct, laplacianMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  have hdiag : (∑ j : Fin (m + 1), (if i = j then etaVec Γ i else 0) * x j) =
      etaVec Γ i * x i := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (by simp)]; simp
  rw [hdiag, etaVec_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_laplacianMatrix_mulVec_of_isSymm {m : ℕ}
    {Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSymm : Γ.IsSymm) (x : Fin (m + 1) → ℝ) :
    x ⬝ᵥ (laplacianMatrix Γ *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Γ i j * (x i - x j) ^ 2 := by
  have h1 : x ⬝ᵥ (laplacianMatrix Γ *ᵥ x) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Γ i j * (x i ^ 2 - x i * x j) := by
    simp only [dotProduct, laplacianMatrix_mulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Γ i j * (x i - x j) ^ 2 =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Γ i j * (x i ^ 2 - x i * x j)) +
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Γ i j * (x j ^ 2 - x j * x i) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Γ i j * (x j ^ 2 - x j * x i) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Γ i j * (x i ^ 2 - x i * x j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [← hSymm.apply i j]
  rw [h1, hsplit, hswap]; ring

/-- Positive semidefiniteness of `laplacianMatrix Γ` for any symmetric nonnegative matrix `Γ`. -/
theorem laplacianMatrix_posSemidef_of_nonneg {m : ℕ}
    {Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSymm : Γ.IsSymm)
    (hNonneg : ∀ i j, 0 ≤ Γ i j) : (laplacianMatrix Γ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_laplacianMatrix_of_isSymm hSymm, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_laplacianMatrix_mulVec_of_isSymm hSymm]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hNonneg i j) (sq_nonneg _))

/-- Loewner upper bound `L(Γ) ≼ (m + 1) I` for any symmetric matrix `Γ` with entries `≤ 1`. -/
theorem card_smul_sub_laplacianMatrix_posSemidef {m : ℕ}
    {Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSymm : Γ.IsSymm) (hLeOne : ∀ i j, Γ i j ≤ 1) :
    (((m + 1 : ℝ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) -
      laplacianMatrix Γ).PosSemidef := by
  have hdecomp : (((m + 1 : ℝ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) - laplacianMatrix Γ) =
      laplacianMatrix (onesMatrix m - Γ) + onesMatrix m := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, laplacianMatrix_apply, ↓reduceIte, Matrix.add_apply, onesMatrix_apply,
        etaVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    · simp [laplacianMatrix_apply, hij, onesMatrix_apply]
  have hSymmC : (onesMatrix m - Γ).IsSymm := by ext i j; simp [onesMatrix_apply, hSymm.apply i j]
  have hOnes : (onesMatrix m).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [onesMatrix_apply], fun x ↦ ?_⟩
    rw [star_trivial, show x ⬝ᵥ (onesMatrix m *ᵥ x) = (∑ i, x i) ^ 2 by
      simp only [dotProduct, Matrix.mulVec, onesMatrix_apply, one_mul]; rw [← Finset.sum_mul, sq]]
    exact sq_nonneg _
  rw [hdecomp]
  exact (laplacianMatrix_posSemidef_of_nonneg hSymmC fun i j ↦ by
    simp [onesMatrix_apply, hLeOne i j]).add hOnes

private lemma maxEig_le_of_smul_sub_posSemidef {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : M.IsHermitian) {c : ℝ}
    (hpsd : (c • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - M).PosSemidef) : maxEig hM ≤ c := by
  let j0 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1)))) 0
  let v0 := hM.eigenvectorBasis j0
  have hv := hM.mulVec_eigenvectorBasis j0
  rw [hM.eigenvalues_apply_equivOfCardEq 0, ← maxEig_def] at hv
  have hnorm : (WithLp.ofLp v0) ⬝ᵥ (WithLp.ofLp v0) = 1 := by
    rw [show (WithLp.ofLp v0) ⬝ᵥ (WithLp.ofLp v0) = ‖v0‖ ^ 2 by
      rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq], hM.eigenvectorBasis.orthonormal.1 j0,
      one_pow]
  have hq := hpsd.dotProduct_mulVec_nonneg (WithLp.ofLp v0)
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, hnorm, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    sub_nonneg] at hq
  exact hq

/-- Uniform upper bound `maxEig(L(Γ)) ≤ m + 1` for any symmetric matrix `Γ` with entries `≤ 1`. -/
theorem maxEig_laplacian_le_card {m : ℕ} {Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hL : (laplacianMatrix Γ).IsHermitian) (hLeOne : ∀ i j, Γ i j ≤ 1) : maxEig hL ≤ m + 1 := by
  refine maxEig_le_of_smul_sub_posSemidef hL (card_smul_sub_laplacianMatrix_posSemidef ?_ hLeOne)
  ext i j; by_cases hij : i = j
  · subst hij; rfl
  · have h := congrFun (congrFun hL i) j
    simp only [Matrix.conjTranspose_apply, star_trivial, laplacianMatrix_apply, hij, Ne.symm hij,
      ↓reduceIte, zero_sub, neg_inj] at h
    simpa [Matrix.transpose_apply] using h

/-- Uniform upper bound `maxEig(A) ≤ λ + μ (m + 1)` for `A = λ I + μ L(Γ)` when `Γ ≤ 1` and
`0 ≤ μ`. -/
theorem maxEig_nonlocalSystemMatrix_le {m : ℕ} {Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam μ : ℝ} (hA : (nonlocalSystemMatrix lam μ Γ).IsHermitian)
    (hLeOne : ∀ i j, Γ i j ≤ 1) (hμ : 0 ≤ μ) : maxEig hA ≤ lam + μ * (m + 1 : ℝ) := by
  refine maxEig_le_of_smul_sub_posSemidef hA ?_
  by_cases hμ0 : μ = 0
  · subst hμ0
    rw [show ((lam + 0 * (m + 1 : ℝ)) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) -
      nonlocalSystemMatrix lam 0 Γ = 0 by simp [nonlocalSystemMatrix_def, scaledLaplacian_def]]
    exact Matrix.PosSemidef.zero
  · have hSymm : Γ.IsSymm := by
      ext i j; by_cases hij : i = j
      · subst hij; rfl
      · have h := congrFun (congrFun hA i) j
        simp only [Matrix.conjTranspose_apply, star_trivial, nonlocalSystemMatrix_def,
          scaledLaplacian_apply, laplacianMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij), hij, Ne.symm hij,
          ↓reduceIte, smul_eq_mul, mul_zero, zero_add, zero_sub, mul_neg, neg_inj] at h
        simpa [Matrix.transpose_apply] using mul_left_cancel₀ hμ0 h
    rw [show ((lam + μ * (m + 1 : ℝ)) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) -
      nonlocalSystemMatrix lam μ Γ = μ • (((m + 1 : ℝ) • 1) - laplacianMatrix Γ) by
      ext i j; simp only [nonlocalSystemMatrix_def, scaledLaplacian_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring]
    exact (card_smul_sub_laplacianMatrix_posSemidef hSymm hLeOne).smul hμ

/-- Uniform spectral-radius bound `ρ(L) ≤ n` on any `GraphLaplacianKernel` (`n = m + 1`). -/
theorem spectralRadius_laplacian_le_card {m : ℕ} (G : GraphLaplacianKernel m) :
    spectralRadiusHerm (isHermitian_laplacianMatrix G) ≤ m + 1 := by
  rw [spectralRadiusHerm_eq_maxEig_of_posSemidef (laplacianMatrix_posSemidef G)]
  exact maxEig_laplacian_le_card (isHermitian_laplacianMatrix G) G.entry_le_one

/-- Uniform spectral-radius bound `ρ(A) ≤ λ + μ n` (`ex_article.tex:1769, 1804`) for `0 ≤ λ` and
`0 ≤ μ`. -/
theorem spectralRadius_nonlocalSystemMatrix_le {m : ℕ} (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    spectralRadiusHerm (isHermitian_nonlocalSystemMatrix G lam μ) ≤ lam + μ * (m + 1 : ℝ) := by
  have hpsd : (nonlocalSystemMatrix lam μ G.mat).PosSemidef := by
    rw [nonlocalSystemMatrix_def, scaledLaplacian_def]
    exact ((Matrix.PosSemidef.one (n := Fin (m + 1)) (R := ℝ)).smul hlam).add
      ((laplacianMatrix_posSemidef G).smul hμ)
  rw [spectralRadiusHerm_eq_maxEig_of_posSemidef hpsd]
  exact maxEig_nonlocalSystemMatrix_le (isHermitian_nonlocalSystemMatrix G lam μ) G.entry_le_one hμ

/-- Uniform condition-number bounds `1 ≤ κ(A) ≤ 1 + μ n / λ` (`ex_article.tex:1806, 1827`) for
`0 < λ` and `0 ≤ μ`. -/
theorem condNumber_nonlocalSystemMatrix_le {m : ℕ} (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    1 ≤ condNumberHerm (isHermitian_nonlocalSystemMatrix G lam μ) ∧
      condNumberHerm (isHermitian_nonlocalSystemMatrix G lam μ) ≤
        1 + (μ * (m + 1 : ℝ)) / lam := by
  rw [condNumber_nonlocalSystemMatrix G hlam hμ]
  have hρ_nonneg : 0 ≤ spectralRadiusHerm (isHermitian_laplacianMatrix G) := by
    rw [spectralRadiusHerm_eq_maxEig_of_posSemidef (laplacianMatrix_posSemidef G)]
    exact maxEig_nonneg_of_posSemidef (laplacianMatrix_posSemidef G)
  have hfac : 0 ≤ μ / lam := div_nonneg hμ hlam.le
  refine ⟨by linarith [mul_nonneg hfac hρ_nonneg], ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (spectralRadius_laplacian_le_card G) hfac
  linarith [show (μ / lam) * (m + 1 : ℝ) = (μ * (m + 1 : ℝ)) / lam by ring]

end UniformSpectralBounds

section SigmaLimitsAndWitness

/-- Asymptotic scalar Gaussian subkernel $s(\sigma; r) = \exp(-(r / \sigma)^2)$. -/
noncomputable def anovaScalar (σ r : ℝ) : ℝ := Real.exp (-(r / σ) ^ 2)

theorem anovaScalar_def (σ r : ℝ) : anovaScalar σ r = Real.exp (-(r / σ) ^ 2) := by rfl

theorem anovaScalar_tendsto_atTop (r : ℝ) :
    Filter.Tendsto (fun σ : ℝ ↦ anovaScalar σ r) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun σ : ℝ ↦ -(r / σ) ^ 2) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds.div_atTop Filter.tendsto_id :
      Filter.Tendsto (fun σ : ℝ ↦ r / σ) Filter.atTop (nhds 0)).pow 2).neg
  simpa [anovaScalar, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h1

theorem anovaScalar_tendsto_zero {r : ℝ} (hr : r ≠ 0) :
    Filter.Tendsto (fun σ : ℝ ↦ anovaScalar σ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hdiv : Filter.Tendsto (fun σ : ℝ ↦ |r| / σ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (abs_pos.mpr hr) tendsto_inv_nhdsGT_zero
  have hsq : Filter.Tendsto (fun σ : ℝ ↦ (r / σ) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hdiv).congr fun _ ↦ by
      rw [Function.comp_apply, div_pow, sq_abs, div_pow]
  simpa [anovaScalar, Function.comp_def] using
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsq)

/-- Limit operator $A_{\sigma \to \infty} = \lambda I + \mu (n I - \mathbf{1}_{n,n})$. -/
def anovaLimitInfty (m : ℕ) (lam μ : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  lam • 1 + μ • (((m + 1 : ℝ) • 1) - onesMatrix m)

theorem anovaLimitInfty_def (m : ℕ) (lam μ : ℝ) :
    anovaLimitInfty m lam μ = lam • 1 + μ • (((m + 1 : ℝ) • 1) - onesMatrix m) := by rfl

/-- Limit operator $A_{1, \sigma \to 0} = \lambda I_n$ when no off-diagonal subkernel achieves
$1$. -/
def anovaLimitZeroOne (m : ℕ) (lam : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := lam • 1

theorem anovaLimitZeroOne_def (m : ℕ) (lam : ℝ) : anovaLimitZeroOne m lam = lam • 1 := by rfl

/-- Limit operator $A_{2, \sigma \to 0} = \lambda I + \mu (\mathrm{diag}(\mathbf{E}\mathbf{1}_n) -
\mathbf{E})$. -/
def anovaLimitZeroTwo {m : ℕ} (lam μ : ℝ) (E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := nonlocalSystemMatrix lam μ E

theorem anovaLimitZeroTwo_def {m : ℕ} (lam μ : ℝ) (E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    anovaLimitZeroTwo lam μ E = nonlocalSystemMatrix lam μ E := by rfl

/-- Zero-diagonal discrete extended ANOVA affinity matrix
$\Gamma_\sigma = (\frac{1}{\mathsf{L}} \sum_{\ell=1}^{\mathsf{L}} s(\sigma; (r_\ell)_{i,j}))$
for $i \neq j$ (`ex_article.tex:1769`). -/
noncomputable def discreteAnovaAffinity {m L : ℕ}
    (r : Fin L → Fin (m + 1) → Fin (m + 1) → ℝ) (σ : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (L : ℝ)⁻¹ * ∑ ℓ : Fin L, anovaScalar σ (r ℓ i j)

@[simp]
theorem discreteAnovaAffinity_apply {m L : ℕ}
    (r : Fin L → Fin (m + 1) → Fin (m + 1) → ℝ) (σ : ℝ) (i j : Fin (m + 1)) :
    discreteAnovaAffinity r σ i j =
      if i = j then 0 else (L : ℝ)⁻¹ * ∑ ℓ : Fin L, anovaScalar σ (r ℓ i j) := by rfl

/-- Small-$\sigma$ limit affinity matrix $\mathbf{E}$ of `discreteAnovaAffinity r σ` as
$\sigma \to 0^+$ (`ex_article.tex:1769`). -/
noncomputable def discreteAnovaZeroLimit {m L : ℕ}
    (r : Fin L → Fin (m + 1) → Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (L : ℝ)⁻¹ * ∑ ℓ : Fin L, if r ℓ i j = 0 then 1 else 0

@[simp]
theorem discreteAnovaZeroLimit_apply {m L : ℕ}
    (r : Fin L → Fin (m + 1) → Fin (m + 1) → ℝ) (i j : Fin (m + 1)) :
    discreteAnovaZeroLimit r i j =
      if i = j then 0 else (L : ℝ)⁻¹ * ∑ ℓ : Fin L, if r ℓ i j = 0 then 1 else 0 := by rfl

/-- Entrywise bounds on the limit matrix $\mathbf{E} = \mathrm{discreteAnovaZeroLimit}\; r$
(`ex_article.tex:1769`): entries lie in $[0, 1]$, diagonal entries vanish, and every strictly
positive entry lies in $[\mathsf{L}^{-1}, 1]$. -/
theorem discreteAnovaZeroLimit_entry_bounds {m L : ℕ} (hL : 0 < L)
    (r : Fin L → Fin (m + 1) → Fin (m + 1) → ℝ) :
    (∀ i j, 0 ≤ discreteAnovaZeroLimit r i j ∧ discreteAnovaZeroLimit r i j ≤ 1) ∧
      (∀ i, discreteAnovaZeroLimit r i i = 0) ∧
      (∀ i j, 0 < discreteAnovaZeroLimit r i j →
        (L : ℝ)⁻¹ ≤ discreteAnovaZeroLimit r i j ∧ discreteAnovaZeroLimit r i j ≤ 1) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hbounds : ∀ i j, 0 ≤ discreteAnovaZeroLimit r i j ∧ discreteAnovaZeroLimit r i j ≤ 1 := by
    intro i j; rw [discreteAnovaZeroLimit_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have h0 : 0 ≤ ∑ ℓ : Fin L, (if r ℓ i j = 0 then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      have h1 : (∑ ℓ : Fin L, (if r ℓ i j = 0 then (1 : ℝ) else 0)) ≤ L := by
        simpa using (Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦
          show (if r ℓ i j = 0 then (1 : ℝ) else 0) ≤ 1 by split_ifs <;> norm_num)
      exact ⟨mul_nonneg (inv_nonneg.mpr hL_pos.le) h0,
        (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL_pos.le)).trans_eq
          (inv_mul_cancel₀ hL_pos.ne')⟩
  refine ⟨hbounds, fun i ↦ by simp, fun i j hpos ↦ ⟨?_, (hbounds i j).2⟩⟩
  rw [discreteAnovaZeroLimit_apply] at hpos ⊢
  have hij : i ≠ j := by rintro rfl; simp at hpos
  simp only [hij, ↓reduceIte] at hpos ⊢
  obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ₀ : Fin L, r ℓ₀ i j = 0 := by by_contra! hne; simp [hne] at hpos
  have hge1 : (1 : ℝ) ≤ ∑ ℓ : Fin L, (if r ℓ i j = 0 then (1 : ℝ) else 0) := by
    simpa [hℓ₀] using Finset.single_le_sum
      (f := fun ℓ : Fin L ↦ if r ℓ i j = 0 then (1 : ℝ) else 0)
      (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ ℓ₀)
  simpa using mul_le_mul_of_nonneg_left hge1 (inv_nonneg.mpr hL_pos.le)

private lemma tendsto_sum {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_nonlocalSystemMatrix_of_entrywise {m : ℕ} {α : Type*} {l : Filter α}
    (lam μ : ℝ) {F : α → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hF : ∀ i j, Filter.Tendsto (fun a ↦ F a i j) l (nhds (M i j))) :
    Filter.Tendsto (fun a ↦ nonlocalSystemMatrix lam μ (F a)) l
      (nhds (nonlocalSystemMatrix lam μ M)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have heq : ∀ Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, nonlocalSystemMatrix lam μ Γ i j =
      (if i = j then lam else 0) + μ * ((if i = j then etaVec Γ i else 0) - Γ i j) := fun Γ ↦ by
    by_cases hij : i = j <;>
      simp [nonlocalSystemMatrix_def, scaledLaplacian_apply, laplacianMatrix_apply, hij]
  simp_rw [heq]
  have heta : Filter.Tendsto (fun a ↦ etaVec (F a) i) l (nhds (etaVec M i)) := by
    simp only [etaVec_apply]; exact tendsto_sum Finset.univ fun k _ ↦ hF i k
  have hdiag : Filter.Tendsto (fun a ↦ if i = j then etaVec (F a) i else 0) l
      (nhds (if i = j then etaVec M i else 0)) := by
    by_cases hij : i = j
    · subst hij; simpa using heta
    · simpa [hij] using tendsto_const_nhds
  exact ((hdiag.sub (hF i j)).const_mul μ).const_add _

/-- Convergence of the discrete extended ANOVA nonlocal system matrix to $A_{\sigma \to \infty}$
as $\sigma \to \infty$ (`ex_article.tex:1769`). -/
theorem nonlocalSystem_discreteAnova_tendsto_atTop {m L : ℕ} (hL : 0 < L)
    (lam μ : ℝ) (r : Fin L → Fin (m + 1) → Fin (m + 1) → ℝ) :
    Filter.Tendsto (fun σ : ℝ ↦ nonlocalSystemMatrix lam μ (discreteAnovaAffinity r σ))
      Filter.atTop (nhds (anovaLimitInfty m lam μ)) := by
  let K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hK : nonlocalSystemMatrix lam μ K = anovaLimitInfty m lam μ := by
    have hetaK : ∀ i : Fin (m + 1), etaVec K i = m := fun i ↦ by
      rw [etaVec_apply]
      simp_rw [show ∀ j : Fin (m + 1), K i j = 1 - if i = j then 1 else 0 from
        fun j ↦ by by_cases hij : i = j <;> simp [K, hij],
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [nonlocalSystemMatrix_def, scaledLaplacian_apply, laplacianMatrix_apply, hetaK i, K,
        Matrix.of_apply, ↓reduceIte, sub_zero, anovaLimitInfty, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.sub_apply, onesMatrix_apply, smul_eq_mul, mul_one]; ring
    · simp [nonlocalSystemMatrix_def, scaledLaplacian_apply, laplacianMatrix_apply, K, hij,
        anovaLimitInfty, onesMatrix_apply]
  rw [← hK]; refine tendsto_nonlocalSystemMatrix_of_entrywise lam μ fun i j ↦ ?_
  by_cases hij : i = j
  · simp [hij, K]
  · simp only [discreteAnovaAffinity_apply, K, Matrix.of_apply, hij, ↓reduceIte]
    have hsum : Filter.Tendsto (fun σ : ℝ ↦ ∑ ℓ : Fin L, anovaScalar σ (r ℓ i j))
        Filter.atTop (nhds (L : ℝ)) := by
      simpa using tendsto_sum Finset.univ fun ℓ _ ↦ anovaScalar_tendsto_atTop (r ℓ i j)
    simpa [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hL.ne' : (L : ℝ) ≠ 0)] using
      hsum.const_mul (L : ℝ)⁻¹

/-- Convergence of the discrete extended ANOVA nonlocal system matrix to
$A_{2, \sigma \to 0} = \lambda I + \mu (\mathrm{diag}(\mathbf{E}\mathbf{1}_n) - \mathbf{E})$
as $\sigma \to 0^+$ (`ex_article.tex:1769`). -/
theorem nonlocalSystem_discreteAnova_tendsto_zero {m L : ℕ}
    (lam μ : ℝ) (r : Fin L → Fin (m + 1) → Fin (m + 1) → ℝ) :
    Filter.Tendsto (fun σ : ℝ ↦ nonlocalSystemMatrix lam μ (discreteAnovaAffinity r σ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (anovaLimitZeroTwo lam μ (discreteAnovaZeroLimit r))) := by
  rw [anovaLimitZeroTwo_def]; refine tendsto_nonlocalSystemMatrix_of_entrywise lam μ fun i j ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [discreteAnovaAffinity_apply, discreteAnovaZeroLimit_apply, hij, ↓reduceIte]
    refine (tendsto_sum Finset.univ fun ℓ _ ↦ ?_).const_mul (L : ℝ)⁻¹
    by_cases hr0 : r ℓ i j = 0
    · simp [hr0, anovaScalar]
    · simpa [hr0] using anovaScalar_tendsto_zero hr0

/-- Convergence of the discrete extended ANOVA nonlocal system matrix to
$A_{1, \sigma \to 0} = \lambda I_n$ as $\sigma \to 0^+$ when all off-diagonal feature differences
are nonzero (`ex_article.tex:1769, 1821`). -/
theorem nonlocalSystem_discreteAnova_tendsto_zero_one {m L : ℕ}
    (lam μ : ℝ) {r : Fin L → Fin (m + 1) → Fin (m + 1) → ℝ}
    (hr : ∀ ℓ i j, i ≠ j → r ℓ i j ≠ 0) :
    Filter.Tendsto (fun σ : ℝ ↦ nonlocalSystemMatrix lam μ (discreteAnovaAffinity r σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (anovaLimitZeroOne m lam)) := by
  have hE0 : discreteAnovaZeroLimit r = 0 := by
    ext i j; by_cases hij : i = j <;> simp [hij, hr _ i j]
  have hlim : anovaLimitZeroTwo lam μ (discreteAnovaZeroLimit r) = anovaLimitZeroOne m lam := by
    rw [hE0, anovaLimitZeroTwo_def, anovaLimitZeroOne_def]
    ext i j; simp [nonlocalSystemMatrix_def, scaledLaplacian_apply, laplacianMatrix_apply,
      etaVec_apply]
  rw [← hlim]; exact nonlocalSystem_discreteAnova_tendsto_zero lam μ r

/-- Symmetry (`IsHermitian`) of `anovaLimitZeroOne m lam`. -/
theorem isHermitian_anovaLimitZeroOne (m : ℕ) (lam : ℝ) :
    (anovaLimitZeroOne m lam).IsHermitian := by
  rw [anovaLimitZeroOne_def]
  exact (Matrix.isHermitian_one (n := Fin (m + 1)) (α := ℝ)).smul (isSelfAdjoint_iff.mpr rfl)

/-- Singleton spectrum `{\lambda}` and unit condition number of `anovaLimitZeroOne m lam`. -/
theorem anovaLimitZeroOne_spectrum (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    spectrum ℝ (anovaLimitZeroOne m lam) = {lam} ∧
      condNumberHerm (isHermitian_anovaLimitZeroOne m lam) = 1 := by
  let hZ := isHermitian_anovaLimitZeroOne m lam
  have hchar : (anovaLimitZeroOne m lam).charpoly =
      (Polynomial.X - Polynomial.C lam) ^ (m + 1) := by
    have hdiag : anovaLimitZeroOne m lam = Matrix.diagonal (fun _ : Fin (m + 1) ↦ lam) := by
      ext i j; by_cases h : i = j <;> simp [anovaLimitZeroOne, h]
    rw [hdiag, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_fin]
  have hspec : spectrum ℝ (anovaLimitZeroOne m lam) = {lam} := by
    ext r
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def, Polynomial.eval_pow,
      pow_eq_zero_iff (Nat.succ_ne_zero m), Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero, Set.mem_singleton_iff]
  have hmax : maxEig hZ = lam := by
    have hm := hZ.eigenvalues_mem_spectrum_real
      ((Fintype.equivOfCardEq (Fintype.card_fin _)) 0)
    rw [hZ.eigenvalues_apply_equivOfCardEq, ← maxEig_def, hspec, Set.mem_singleton_iff] at hm
    exact hm
  have hmin : minEig hZ = lam := by
    have hm := hZ.eigenvalues_mem_spectrum_real
      ((Fintype.equivOfCardEq (Fintype.card_fin _)) (finCongr (Fintype.card_fin _).symm
        (Fin.last m)))
    rw [hZ.eigenvalues_apply_equivOfCardEq, ← minEig_def, hspec, Set.mem_singleton_iff] at hm
    exact hm
  exact ⟨hspec, by rw [condNumberHerm_def, hmax, hmin, div_self hlam.ne']⟩

/-- Exact two-point spectrum of $A_{\sigma \to \infty}$: $\lambda$ on $\mathrm{span}(\mathbf{1}_n)$
and $\lambda + \mu n$ on $\mathbf{1}_n^\perp$. -/
theorem anovaLimitInfty_eigenspace {m : ℕ} (lam μ : ℝ) :
    anovaLimitInfty m lam μ *ᵥ onesVec m = lam • onesVec m ∧
      ∀ v : Fin (m + 1) → ℝ, onesVec m ⬝ᵥ v = 0 →
        anovaLimitInfty m lam μ *ᵥ v = (lam + μ * (m + 1 : ℝ)) • v := by
  constructor
  · rw [anovaLimitInfty, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h1 : onesMatrix m *ᵥ onesVec m = (m + 1 : ℝ) • onesVec m := by
      ext i; simp [Matrix.mulVec, dotProduct]
    rw [h1, sub_self, smul_zero, add_zero]
  · intro v hv
    rw [anovaLimitInfty, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h1 : onesMatrix m *ᵥ v = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct] using hv
    rw [h1, sub_zero, smul_smul, ← add_smul]

/-- `anovaLimitInfty m lam μ` coincides with `nonlocalSystemMatrix lam μ` of the complete graph
`completeGraphKernel m`. -/
theorem anovaLimitInfty_eq_nonlocalSystem_completeGraph {m : ℕ} [NeZero m] (lam μ : ℝ) :
    anovaLimitInfty m lam μ = nonlocalSystemMatrix lam μ (completeGraphKernel m).mat := by
  have heta : ∀ i : Fin (m + 1), etaVec (completeGraphKernel m).mat i = m := fun i ↦ by
    rw [etaVec_apply]
    have h1 : ∀ j : Fin (m + 1), (completeGraphKernel m).mat i j = 1 - if i = j then 1 else 0 :=
      fun j ↦ by by_cases hij : i = j <;> simp [hij]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [anovaLimitInfty, nonlocalSystemMatrix_def, scaledLaplacian_apply,
      laplacianMatrix_apply, heta i, completeGraphKernel_mat_apply,
      ↓reduceIte, sub_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.sub_apply, onesMatrix_apply, smul_eq_mul, mul_one]
    ring
  · simp [anovaLimitInfty, nonlocalSystemMatrix_def, scaledLaplacian_apply, laplacianMatrix_apply,
      completeGraphKernel_mat_apply, hij, onesMatrix_apply]

/-- Exact two-point spectrum of $\mathsf{P}_a^{-1} A_{\sigma \to \infty}$ (`ex_article.tex:1820`):
$\Sigma(\mathsf{P}_a^{-1} A_\infty) = \{\lambda[\lambda+\mu(n-1)]^{-1},\;
(\lambda+\mu n)[\lambda+\mu(n-1)]^{-1}\}$ with upper eigenvalue in $[1, 2]$ for $n \ge 2$. -/
theorem spectrum_jacobiPrecond_anovaLimitInfty {m : ℕ} [NeZero m] {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    spectrum ℝ ((jacobiPrecond (completeGraphKernel m) lam μ)⁻¹ * anovaLimitInfty m lam μ) =
        {lam / (lam + μ * m), (lam + μ * (m + 1 : ℝ)) / (lam + μ * m)} ∧
      1 ≤ (lam + μ * (m + 1 : ℝ)) / (lam + μ * m) ∧
      (lam + μ * (m + 1 : ℝ)) / (lam + μ * m) ≤ 2 := by
  have hetaG : ∀ i : Fin (m + 1), (completeGraphKernel m).etaVec i = m := fun i ↦ by
    rw [GraphLaplacianKernel.etaVec_apply]
    have h1 : ∀ j : Fin (m + 1), (completeGraphKernel m).mat i j = 1 - if i = j then 1 else 0 :=
      fun j ↦ by by_cases hij : i = j <;> simp [hij]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
  have heta : ∀ i : Fin (m + 1), etaVec (completeGraphKernel m).mat i = m := fun i ↦ by
    rw [etaVec_apply, ← GraphLaplacianKernel.etaVec_apply, hetaG i]
  have hc_pos : 0 < lam + μ * m := by positivity
  have hP_inv : (jacobiPrecond (completeGraphKernel m) lam μ)⁻¹ =
      (lam + μ * m)⁻¹ • (1 : Matrix (Fin (m + 1)) _ ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [jacobiPrecond_def, Matrix.smul_mul, Matrix.one_mul]; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, jacobiPrecondDiag_apply, hetaG i,
        smul_eq_mul, Matrix.one_apply_eq]
      exact inv_mul_cancel₀ hc_pos.ne'
    · simp [hij]
  have hE_eq : deflatedLaplacianBlock (completeGraphKernel m).mat =
      (m + 1 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j; rw [deflatedLaplacianBlock_def]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.submatrix_apply, laplacianMatrix_apply, ↓reduceIte,
        heta i.succ, completeGraphKernel_mat_apply, Matrix.vecMulVec_apply,
        Fin.succ_ne_zero i, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
    · have hs : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
      simp only [Matrix.add_apply, Matrix.submatrix_apply, laplacianMatrix_apply, hs, ↓reduceIte,
        completeGraphKernel_mat_apply, Matrix.vecMulVec_apply, Fin.succ_ne_zero i,
        Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, mul_one]; ring
  let G := completeGraphKernel m
  have hconj : onesBasisMatrixQInv m *
      ((jacobiPrecond G lam μ)⁻¹ * anovaLimitInfty m lam μ) * onesBasisMatrixQ m =
      blockDiagScalar (lam / (lam + μ * m))
        (((lam + μ * (m + 1 : ℝ)) / (lam + μ * m)) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    rw [hP_inv, anovaLimitInfty_eq_nonlocalSystem_completeGraph, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, onesBasisMatrixQInv_mul_nonlocalSystem_mul_Q G lam μ, hE_eq]
    ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [blockDiagScalar_zero_zero, div_eq_inv_mul]
    · simp [blockDiagScalar_zero_succ]
    · simp [blockDiagScalar_succ_zero]
    · by_cases hij : i' = j'
      · subst hij
        simp only [Matrix.smul_apply, blockDiagScalar_succ_succ, Matrix.add_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one]
        rw [div_eq_inv_mul]; ring
      · simp [blockDiagScalar_succ_succ, hij]
  have hQ_unit : IsUnit (onesBasisMatrixQ m) :=
    IsUnit.of_mul_eq_one (onesBasisMatrixQInv m) (onesBasisMatrixQ_mul_inv m)
  have hQ_inv : (onesBasisMatrixQ m)⁻¹ = onesBasisMatrixQInv m :=
    Matrix.inv_eq_left_inv (onesBasisMatrixQInv_mul m)
  have hsim : similarityTransform (onesBasisMatrixQ m)
      ((jacobiPrecond G lam μ)⁻¹ * anovaLimitInfty m lam μ) =
      blockDiagScalar (lam / (lam + μ * m))
        (((lam + μ * (m + 1 : ℝ)) / (lam + μ * m)) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    rw [similarityTransform_def, hQ_inv]; exact hconj
  have hchar : ((jacobiPrecond G lam μ)⁻¹ * anovaLimitInfty m lam μ).charpoly =
      (Polynomial.X - Polynomial.C (lam / (lam + μ * m))) *
        (Polynomial.X - Polynomial.C ((lam + μ * (m + 1 : ℝ)) / (lam + μ * m))) ^ m := by
    rw [← charpoly_similarityTransform hQ_unit, hsim, charpoly_blockDiagScalar]; congr 1
    have hdiag : (((lam + μ * (m + 1 : ℝ)) / (lam + μ * m)) •
        (1 : Matrix (Fin m) (Fin m) ℝ)) =
        Matrix.diagonal (fun _ : Fin m ↦ (lam + μ * (m + 1 : ℝ)) / (lam + μ * m)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_fin]
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  refine ⟨?_, (one_le_div hc_pos).mpr (by nlinarith), (div_le_iff₀ hc_pos).mpr (by nlinarith)⟩
  ext r
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def, Polynomial.eval_mul,
    Polynomial.eval_pow, mul_eq_zero, pow_eq_zero_iff (NeZero.ne m), Polynomial.eval_sub,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, sub_eq_zero,
    sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Non-degenerate intended-domain preconditioning witness on the 3-vertex complete graph
`completeGraphKernel 2` ($n = 3$, $\lambda = 1$, $\mu = 1$): all diagonal and dense preconditioner
dominance and spectral hypotheses hold simultaneously, with
$\mathsf{P}_a \preccurlyeq \mathsf{P}_b \preccurlyeq \sqrt{2}\, \mathsf{P}_a$ and generalized
Rayleigh quotients bounded strictly inside $[1/3, 2]$. -/
theorem preconditioning_completeGraph_witness :
    let G := completeGraphKernel 2
    let d := ell2DiagPrecondDiag G 1 1
    (∀ i, jacobiPrecondDiag G 1 1 i ≤ d i) ∧
      (∀ i, d i ≤ Real.sqrt 2 * jacobiPrecondDiag G 1 1 i) ∧
      (ell2DiagPrecond G 1 1 - jacobiPrecond G 1 1).PosSemidef ∧
      (∀ x : Fin 3 → ℝ, x ≠ 0 →
        (1 : ℝ) / 3 ≤ genRayleigh (nonlocalSystemMatrix 1 1 G.mat) (jacobiPrecond G 1 1) x ∧
          genRayleigh (nonlocalSystemMatrix 1 1 G.mat) (jacobiPrecond G 1 1) x ≤ 2) := by
  let G := completeGraphKernel 2
  have h1 : 0 < (1 : ℝ) := one_pos
  have hμ : 0 ≤ (1 : ℝ) := zero_le_one
  refine ⟨(jacobi_le_ell2DiagPrecond G h1 hμ).1, (ell2DiagPrecond_le_sqrt_two_jacobi G h1 hμ).1,
    (jacobi_le_ell2DiagPrecond G h1 hμ).2, fun x hx ↦ ?_⟩
  have hray := rayleigh_jacobiPrecond_bounds G h1 hμ hx
  have hη_max : vecMax G.etaVec = 2 := by
    have hrow : ∀ i : Fin 3, G.etaVec i = 2 := fun i ↦ by
      rw [G.etaVec_apply, Fin.sum_univ_three]
      fin_cases i <;> norm_num [G, completeGraphKernel_mat_apply]
    obtain ⟨i₀, hi₀⟩ := exists_eq_vecMax G.etaVec
    exact le_antisymm (by rw [← hi₀, hrow i₀]) (by rw [← hrow 0]; exact le_vecMax G.etaVec 0)
  have hlo : (1 : ℝ) / 3 ≤ 1 / (1 + 1 * vecMax G.etaVec) := by rw [hη_max]; norm_num
  exact ⟨hlo.trans hray.1, hray.2.trans (min_le_left _ _)⟩

end SigmaLimitsAndWitness

section ZeroLimitComponentsAndMultiplicity

/-- Count $d_1$ of isolated vertices (`etaVec E i = 0`) of `E` (`ex_article.tex:1821`). -/
noncomputable def isolatedNodeCount {m : ℕ} (E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℕ :=
  {i : Fin (m + 1) | etaVec E i = 0}.ncard

theorem isolatedNodeCount_def {m : ℕ} (E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    isolatedNodeCount E = {i : Fin (m + 1) | etaVec E i = 0}.ncard := by rfl

/-- Count $d_2$ of connected components of size $\ge 2$ in `supportSimpleGraph E hSymm`
(`ex_article.tex:1821`). -/
noncomputable def nontrivialCompCount {m : ℕ}
    (E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hSymm : E.IsSymm) : ℕ :=
  {c : (supportSimpleGraph E hSymm).ConnectedComponent | 2 ≤ c.supp.ncard}.ncard

theorem nontrivialCompCount_def {m : ℕ}
    (E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hSymm : E.IsSymm) :
    nontrivialCompCount E hSymm =
      {c : (supportSimpleGraph E hSymm).ConnectedComponent | 2 ≤ c.supp.ncard}.ncard := by rfl

/-- A vertex `i` is isolated in `supportSimpleGraph E hSymm` iff `(E 1_n)_i = 0`
(`ex_article.tex:1821`). -/
theorem isolated_iff_etaVec_eq_zero {m : ℕ} {E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hSymm : E.IsSymm) (hNonneg : ∀ i j, 0 ≤ E i j) (hDiag : ∀ i, E i i = 0) (i : Fin (m + 1)) :
    (∀ j, ¬ (supportSimpleGraph E hSymm).Adj i j) ↔ etaVec E i = 0 := by
  rw [etaVec_apply]
  refine ⟨fun hiso ↦ Finset.sum_eq_zero fun j _ ↦ ?_, fun hsum j hadj ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; exact hDiag i
    · linarith [hNonneg i j,
        show ¬ 0 < E i j from fun hp ↦ hiso j ((supportSimpleGraph_adj E hSymm i j).mpr ⟨hij, hp⟩)]
  · exact (((supportSimpleGraph_adj E hSymm i j).mp hadj).2).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hNonneg i k).mp hsum j (Finset.mem_univ j))

/-- At an isolated vertex (`etaVec E i = 0`), `Pi.single i 1` is an eigenvector of
$A_{2, \sigma \to 0}$ with eigenvalue $\lambda$ and of the Jacobi-preconditioned limit operator
with eigenvalue $1$ (`ex_article.tex:1822`). -/
theorem jacobiPrecond_anovaLimitZeroTwo_isolated {m : ℕ}
    {E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSymm : E.IsSymm)
    (hNonneg : ∀ a b, 0 ≤ E a b) {i : Fin (m + 1)} (heta : etaVec E i = 0)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    anovaLimitZeroTwo lam μ E *ᵥ Pi.single i 1 = lam • Pi.single i 1 ∧
      ((Matrix.diagonal fun k ↦ lam + μ * etaVec E k)⁻¹ *
        anovaLimitZeroTwo lam μ E) *ᵥ Pi.single i 1 = Pi.single i 1 ∧
      (1 : ℝ) ∈ spectrum ℝ
        ((Matrix.diagonal fun k ↦ lam + μ * etaVec E k)⁻¹ * anovaLimitZeroTwo lam μ E) := by
  have hrow : ∀ j : Fin (m + 1), E i j = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hNonneg i k).mp
      (by simpa [etaVec_apply] using heta) j (Finset.mem_univ j)
  have hcol : ∀ j : Fin (m + 1), E j i = 0 := fun j ↦ by
    simpa [Matrix.transpose_apply, hrow j] using hSymm.apply i j
  have hLv : laplacianMatrix E *ᵥ Pi.single i (1 : ℝ) = 0 := by
    ext j; rw [laplacianMatrix_mulVec_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [hrow k]
    · by_cases hki : k = i
      · subst hki; simp [hcol j]
      · simp [hji, hki]
  have hAv : anovaLimitZeroTwo lam μ E *ᵥ Pi.single i (1 : ℝ) = lam • Pi.single i 1 := by
    rw [anovaLimitZeroTwo_def, nonlocalSystemMatrix_def, scaledLaplacian_def, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hLv, smul_zero, add_zero]
  let d : Fin (m + 1) → ℝ := fun k ↦ lam + μ * etaVec E k
  have hd_pos : ∀ k : Fin (m + 1), 0 < d k := fun k ↦ add_pos_of_pos_of_nonneg hlam
    (mul_nonneg hμ (by rw [etaVec_apply]; exact Finset.sum_nonneg fun j _ ↦ hNonneg k j))
  have hd_inv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k ↦ (d k)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_; rw [Matrix.diagonal_mul_diagonal]; ext k j
    by_cases hkj : k = j
    · subst hkj; simp [inv_mul_cancel₀ (hd_pos k).ne']
    · simp [hkj]
  have hPv : ((Matrix.diagonal d)⁻¹ * anovaLimitZeroTwo lam μ E) *ᵥ Pi.single i (1 : ℝ) =
      Pi.single i 1 := by
    rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, hd_inv]; ext j
    rw [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp [d, -etaVec_apply, heta, mul_inv_cancel₀ hlam.ne']
    · simp [hji]
  refine ⟨hAv, hPv, ?_⟩
  rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
  let M := (Matrix.diagonal d)⁻¹ * anovaLimitZeroTwo lam μ E
  have hsub0 : (algebraMap ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) 1 - M) *ᵥ
      Pi.single i (1 : ℝ) = 0 := by
    rw [map_one, Matrix.sub_mulVec, Matrix.one_mulVec, hPv, sub_self]
  have hmul0 : (↑u⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ
      ((↑u : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ Pi.single i (1 : ℝ)) = 0 := by
    rw [hu, hsub0, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at hmul0
  simpa using congrFun hmul0 i

private lemma supp_connectedComponentMk_eq_singleton_iff {m : ℕ}
    {E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSymm : E.IsSymm)
    (hNonneg : ∀ i j, 0 ≤ E i j) (hDiag : ∀ i, E i i = 0) (i : Fin (m + 1)) :
    ((supportSimpleGraph E hSymm).connectedComponentMk i).supp = {i} ↔ etaVec E i = 0 := by
  let G_E := supportSimpleGraph E hSymm
  rw [← isolated_iff_etaVec_eq_zero hSymm hNonneg hDiag i]
  refine ⟨fun hsupp j hadj ↦ ?_, fun hiso ↦ ?_⟩
  · have hj_mem : j ∈ (G_E.connectedComponentMk i).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
    rw [hsupp, Set.mem_singleton_iff] at hj_mem; exact hadj.ne hj_mem.symm
  · ext v; rw [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff,
      SimpleGraph.ConnectedComponent.eq]
    refine ⟨fun hr ↦ ?_, fun hv ↦ by subst hv; exact SimpleGraph.Reachable.refl _⟩
    obtain ⟨w⟩ := hr.symm; cases w with | nil => rfl | cons hadj _ => exact (hiso _ hadj).elim

/-- Exact geometric multiplicity of $\lambda$ for $A_{2, \sigma \to 0}$ when $\mu > 0$:
$\dim_{\mathbb{R}} \ker(A_{2, \sigma \to 0} - \lambda I) = d_1 + d_2$, repairing the $+ 1$ typo
in `ex_article.tex:1822` (see `README.md#formalization-notes`). -/
theorem finrank_ker_anovaLimitZeroTwo_sub_lam {m : ℕ}
    {E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSymm : E.IsSymm)
    (hNonneg : ∀ i j, 0 ≤ E i j) (hDiag : ∀ i, E i i = 0)
    (lam : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (anovaLimitZeroTwo lam μ E - lam • 1))) =
      isolatedNodeCount E + nontrivialCompCount E hSymm := by
  let G_E := supportSimpleGraph E hSymm
  have hker_iff : ∀ x : Fin (m + 1) → ℝ,
      x ∈ LinearMap.ker (Matrix.toLin' (anovaLimitZeroTwo lam μ E - lam • 1)) ↔
        ∀ i j : Fin (m + 1), G_E.Adj i j → x i = x j := fun x ↦ by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, show anovaLimitZeroTwo lam μ E - lam • 1 =
      μ • laplacianMatrix E by simp [anovaLimitZeroTwo_def, nonlocalSystemMatrix_def,
        scaledLaplacian_def], Matrix.smul_mulVec, smul_eq_zero, or_iff_right hμ.ne']
    refine ⟨fun hx i j hadj ↦ ?_, fun hadj_eq ↦ ?_⟩
    · have hq : x ⬝ᵥ (laplacianMatrix E *ᵥ x) = 0 := by simp [hx]
      rw [dotProduct_laplacianMatrix_mulVec_of_isSymm hSymm] at hq
      have hi : ∑ b : Fin (m + 1), E i b * (x i - x b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ mul_nonneg (hNonneg a b) (sq_nonneg _)).mp
          (by linarith) i (Finset.mem_univ i)
      have hij0 : E i j * (x i - x j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          mul_nonneg (hNonneg i b) (sq_nonneg _)).mp hi j (Finset.mem_univ j)
      have hp : 0 < E i j := ((supportSimpleGraph_adj E hSymm i j).mp hadj).2
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hij0).resolve_left hp.ne')]
    · ext i; rw [Pi.zero_apply, laplacianMatrix_mulVec_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · by_cases he : E i j = 0
        · simp [he]
        · rw [hadj_eq i j ((supportSimpleGraph_adj E hSymm i j).mpr
            ⟨hij, lt_of_le_of_ne (hNonneg i j) (Ne.symm he)⟩), sub_self, mul_zero]
  have hadj_iff_comp : ∀ x : Fin (m + 1) → ℝ, (∀ i j, G_E.Adj i j → x i = x j) ↔
      ∀ i j, G_E.connectedComponentMk i = G_E.connectedComponentMk j → x i = x j := fun x ↦ by
    refine ⟨fun h ↦ ?_, fun h i j hadj ↦
      h i j (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)⟩
    have hreach : ∀ i j, G_E.Reachable i j → x i = x j := by
      rintro i j ⟨w⟩; induction w with | nil => rfl | cons ha _ ih => exact (h _ _ ha).trans ih
    exact fun i j hmk ↦ hreach i j (SimpleGraph.ConnectedComponent.exact hmk)
  let equivKer : (G_E.ConnectedComponent → ℝ) ≃ₗ[ℝ]
      LinearMap.ker (Matrix.toLin' (anovaLimitZeroTwo lam μ E - lam • 1)) :=
    { toFun := fun f ↦ ⟨fun i ↦ f (G_E.connectedComponentMk i),
        (hker_iff _).mpr ((hadj_iff_comp _).mpr fun _ _ hmk ↦ congrArg f hmk)⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      invFun := fun v ↦ SimpleGraph.ConnectedComponent.lift v.1 fun i j p _ ↦
        (hadj_iff_comp v.1).mp ((hker_iff v.1).mp v.2) i j
          (SimpleGraph.ConnectedComponent.sound p.reachable)
      left_inv := fun f ↦ by ext c; refine c.ind fun _ ↦ ?_; rfl
      right_inv := fun _ ↦ by ext; rfl }
  obtain ⟨_⟩ := nonempty_fintype G_E.ConnectedComponent
  rw [← equivKer.finrank_eq, Module.finrank_pi, ← Nat.card_eq_fintype_card]
  let S₁ : Set G_E.ConnectedComponent := {c | c.supp.ncard = 1}
  have hpart : S₁.ncard + S₁ᶜ.ncard = Nat.card G_E.ConnectedComponent :=
    Set.ncard_add_ncard_compl S₁
  have hcompl : S₁ᶜ = {c : G_E.ConnectedComponent | 2 ≤ c.supp.ncard} := by
    ext c; obtain ⟨v, hv⟩ := c.nonempty_supp
    have hpos : 1 ≤ c.supp.ncard := by
      simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hv)
    simp only [S₁, Set.mem_compl_iff, Set.mem_ofPred_eq]; omega
  have hiso_eq : isolatedNodeCount E = S₁.ncard := by
    rw [isolatedNodeCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : {i : Fin (m + 1) | etaVec E i = 0} ↦
        ⟨G_E.connectedComponentMk x.1, by
          have hs := (supp_connectedComponentMk_eq_singleton_iff hSymm hNonneg hDiag x.1).mpr x.2
          change (G_E.connectedComponentMk x.1).supp.ncard = 1
          rw [hs, Set.ncard_singleton]⟩) ⟨?_, ?_⟩)
    · rintro ⟨i, hi⟩ ⟨j, _⟩ heq
      have hj_mem : j ∈ (G_E.connectedComponentMk i).supp :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr (congrArg Subtype.val heq).symm
      rw [(supp_connectedComponentMk_eq_singleton_iff hSymm hNonneg hDiag i).mpr hi,
        Set.mem_singleton_iff] at hj_mem
      exact Subtype.ext hj_mem.symm
    · rintro ⟨c, hc⟩; obtain ⟨i, hi_supp⟩ := Set.ncard_eq_one.mp hc
      have hmk : G_E.connectedComponentMk i = c :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff c i).mp
          (by rw [hi_supp]; exact Set.mem_singleton i)
      exact ⟨⟨i, (supp_connectedComponentMk_eq_singleton_iff hSymm hNonneg hDiag i).mp
        (hmk ▸ hi_supp)⟩, Subtype.ext hmk⟩
  rw [← hpart, hiso_eq, hcompl, nontrivialCompCount_def]

/-- Genuine $3 \times 3$ discrete-ANOVA limit witness (`ex_article.tex:1821–1822`,
`README.md#formalization-notes`):
on the 3-pixel feature profile $(0, 0, 1)^\top$ ($n = 3$, $\mathsf{L} = 1$),
$\mathbf{E} = \mathrm{discreteAnovaZeroLimit}\; r$ has $d_1 = 1$ isolated node (vertex $2$),
$d_2 = 1$ connected component of size $\ge 2$ ($\{0, 1\}$), and
$\dim_{\mathbb{R}} \ker(A_{2, \sigma \to 0} - \lambda I) = 2 = d_1 + d_2 \neq d_1 + d_2 + 1$. -/
theorem anovaLimitZeroTwo_multiplicity_ne_add_one_witness :
    let r : Fin 1 → Fin 3 → Fin 3 → ℝ := fun _ i j ↦ ![0, 0, 1] i - ![0, 0, 1] j
    let E : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    E = discreteAnovaZeroLimit r ∧
      ∃ hSymm : E.IsSymm,
        (∀ i j, 0 ≤ E i j ∧ E i j ≤ 1) ∧ (∀ i, E i i = 0) ∧
        isolatedNodeCount E = 1 ∧ nontrivialCompCount E hSymm = 1 ∧
        Module.finrank ℝ
          (LinearMap.ker (Matrix.toLin' (anovaLimitZeroTwo 1 1 E - (1 : ℝ) • 1))) = 2 ∧
        Module.finrank ℝ
          (LinearMap.ker (Matrix.toLin' (anovaLimitZeroTwo 1 1 E - (1 : ℝ) • 1))) ≠
          isolatedNodeCount E + nontrivialCompCount E hSymm + 1 := by
  intro r E
  have hE_lim : E = discreteAnovaZeroLimit r := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, r]
  have hSymm : E.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have hBounds : ∀ i j, 0 ≤ E i j ∧ E i j ≤ 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [E]
  have hDiag : ∀ i, E i i = 0 := by intro i; fin_cases i <;> simp [E]
  have heta : ∀ i : Fin 3, etaVec E i = if i = 2 then 0 else 1 := fun i ↦ by
    rw [etaVec_apply, Fin.sum_univ_three]; fin_cases i <;> norm_num [E]
  have hiso : isolatedNodeCount E = 1 := by
    rw [isolatedNodeCount_def, show {i : Fin 3 | etaVec E i = 0} = {2} by
      ext i; fin_cases i <;> simp [-etaVec_apply, heta], Set.ncard_singleton]
  have hcomp : nontrivialCompCount E hSymm = 1 := by
    rw [nontrivialCompCount_def]
    let G_E := supportSimpleGraph E hSymm
    let c0 := G_E.connectedComponentMk 0
    have hmk10 : G_E.connectedComponentMk 1 = c0 :=
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (by simp [G_E, E])).symm
    have hc0_card : 2 ≤ c0.supp.ncard := by
      have hsub : ({0, 1} : Set (Fin 3)) ⊆ c0.supp := fun v hv ↦ by
        rcases hv with rfl | h1
        · rfl
        · rw [Set.mem_singleton_iff] at h1; subst h1
          exact (SimpleGraph.ConnectedComponent.mem_supp_iff c0 1).mpr hmk10
      simpa [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)] using Set.ncard_le_ncard hsub
    have hc2_card : ¬ 2 ≤ (G_E.connectedComponentMk 2).supp.ncard := by
      rw [(supp_connectedComponentMk_eq_singleton_iff hSymm
        (fun i j ↦ (hBounds i j).1) hDiag 2).mpr (by simp [-etaVec_apply, heta]),
        Set.ncard_singleton]; omega
    have hset : {c : G_E.ConnectedComponent | 2 ≤ c.supp.ncard} = {c0} := by
      ext c; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨c.ind fun i hi ↦ ?_, fun hc ↦ hc.symm ▸ hc0_card⟩
      fin_cases i
      · rfl
      · exact hmk10
      · exact (hc2_card hi).elim
    rw [hset, Set.ncard_singleton]
  have hfin : Module.finrank ℝ
      (LinearMap.ker (Matrix.toLin' (anovaLimitZeroTwo 1 1 E - (1 : ℝ) • 1))) = 2 := by
    rw [finrank_ker_anovaLimitZeroTwo_sub_lam hSymm (fun i j ↦ (hBounds i j).1) hDiag 1 one_pos,
      hiso, hcomp]
  exact ⟨hE_lim, hSymm, hBounds, hDiag, hiso, hcomp, hfin, by omega⟩

end ZeroLimitComponentsAndMultiplicity

end Papers.arxiv_2407_06834

end
