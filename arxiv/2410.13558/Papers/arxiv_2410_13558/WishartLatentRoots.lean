module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import Papers.arxiv_2410_13558.TraceMomentExpansion
public import Papers.arxiv_2410_13558.VandermondeLimit
public import Papers.arxiv_2410_13558.ZonalRecursion
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import Papers.arxiv_2410_13558.GivensTrace

/-!
# Distribution of Wishart Latent Roots and Zonal Polynomials up to Degree 6

Formalizes Section 6.1 ("Distribution of latent roots of the non-central Wishart distribution",
lines 608–647) and Appendix A ("Zonal polynomials up to `f = 6` degrees", Table 1, lines 650–751)
of Haoming Wang, *An explicit formula for zonal polynomials* (`arXiv:2410.13558`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2410_13558.wishartNormConst`,
  `Papers.arxiv_2410_13558.wishartNormConst_eq_inv_multivariateGamma`, and
  `Papers.arxiv_2410_13558.nonsingularWishartPDFReal_orth_diag`: Wishart normalizing constant
  `c = (2^{mn/2} π^{m(m-1)/4} ∏_{i=1}^m Γ((n + 1 - i)/2) |Σ|^{n/2})⁻¹` and evaluation of
  `TauCeti.Probability.nonsingularWishartPDFReal` at `X = U D_l Uᵀ` (Section 6.1, lines 612–623).
* `Papers.arxiv_2410_13558.wishart_exponent_trace_split`: exact trace splitting
  `-(1/2) tr(Σ⁻¹ U D_l Uᵀ) = -(1/(2λ)) ∑ l_i + (1/2) tr(D_β Q D_l Qᵀ)` with `Σ = Vᵀ D_λ V`,
  `Q = V U`, and `β_i = 1/λ - 1/λ_i` (Section 6.1, lines 624–631).
* `Papers.arxiv_2410_13558.exp_half_trace_quad_eq_tsum` and
  `Papers.arxiv_2410_13558.orthHaarExpectation_exp_half_trace_quad_eq_tsum_msymm`: exponential
  series expansion and termwise Haar integration over `O(m)` in monomial symmetric polynomials
  (Section 6.1, lines 638–646).
* `Papers.arxiv_2410_13558.partDeg1` .. `Papers.arxiv_2410_13558.partDeg6`,
  `Papers.arxiv_2410_13558.zonalTablePoly1` .. `Papers.arxiv_2410_13558.zonalTablePoly6`, and
  `Papers.arxiv_2410_13558.trace_pow_one_eq_sum_zonalTable` ..
  `Papers.arxiv_2410_13558.trace_pow_six_eq_sum_zonalTable`: complete Appendix A Table 1
  for all 29 partitions of degrees `f = 1, …, 6`, verifying `chi2kOne κ` and the trace-power
  decomposition `(2^f f! / (2f)!) ∑_{κ ⊢ f} χ_{2κ}(1) Z_κ(A) = s_1^f` for all `n : ℕ`.

## Source correspondence

* `inventiones.tex` Section 6.1 (lines 608–647):
  * Normalizing constant & Wishart density (lines 612–623): `wishartNormConst`,
    `wishartNormConst_eq_inv_multivariateGamma`, `nonsingularWishartPDFReal_orth_diag`.
  * Exponential trace splitting (lines 624–631): `inv_orth_transpose_mul_diagonal_mul`,
    `wishart_exponent_trace_split`.
  * Exponential power series & Haar integration (lines 638–646):
    `exp_half_trace_quad_eq_tsum`, `orthHaarExpectation_exp_half_trace_quad`,
    `orthHaarExpectation_exp_half_trace_quad_eq_tsum_msymm`, `wishart_zonal_series_prefactor`,
    `erratum_line631_Q_transpose_counterexample`,
    `erratum_line644_characteristic_manifold_vol`, `erratum_line644_denominator_zonal_I`.
* `inventiones.tex` Appendix A, Table 1 (lines 650–751):
  * Degrees `f = 1..6` (all 29 partitions): `partDeg1`..`partDeg6`,
    `zonalTablePoly1`..`zonalTablePoly6`, `chi2kOne_eq_table1`..`chi2kOne_eq_table6`,
    `trace_pow_one_eq_sum_zonalTable`..`trace_pow_six_eq_sum_zonalTable`,
    `zonalPoly_eq_zonalTablePoly1`, `zonalPoly_eq_zonalTablePoly2`,
    `erratum_table1_line719_2_2_1`, `erratum_table1_line720_2_1_1_1`,
    `erratum_table1_line722_1_5`.

## Formalization notes

* In `inventiones.tex` Section 6.1 (line 631), the orthogonal
  change of variables is written `Q = V' U` with `Σ = V' D_λ V`; with `Σ = Vᵀ D_λ V`, substituting
  `Σ⁻¹ = Vᵀ D_{λ⁻¹} V` into `tr(Σ⁻¹ U D_l Uᵀ)` yields `tr(D_{λ⁻¹} (V U) D_l (V U)ᵀ)`, so
  `Q = V U` (`erratum_line631_Q_transpose_counterexample`).
* In Section 6.1 (line 644), multiplying the exponential Taylor coefficient `1 / (f! 2^f)`
  (line 640) by the Eq. (1.2) conversion factor `2^f f! / (2f)!` yields the exact zonal-series
  prefactor `1 / (2f)!` (`wishart_zonal_series_prefactor`; line 644 prints `(2 f!)` for `(2f)!`).
  However, the leading volume factor prints `π^{m(m+1)/2} / ∏_{i=1}^m Γ((m + 1 - i)/2)` in place
  of `V(ℭ_II) = π^{m(m+1)/4} / ∏_{i=1}^m Γ((m + 1 - i)/2)`
  (`erratum_line644_characteristic_manifold_vol`), and the summand places `Z_f(l)` in the
  denominator of `(N(2f_1, …, 2f_m) / Z_f(l)) Z_f(β) Z_f(l)` instead of `Z_f(I_m)` (cf. Eqs. (1.1),
  (1.3); `erratum_line644_denominator_zonal_I`).
* In Appendix A Table 1 (lines 719–722, `f = 5`), the displayed polynomials for `(2^2 1)`,
  `(2 1^3)`, and `(1^5)` contain typographical truncations/OCR garbles (`+5 s_1 s_2^2 ...`
  omitting `s_1^5`, `-40 s_1^2 s_1^2 s_3^2 ...`, an extra duplicated row on line 721, and
  `s_1^5 - 10 s_1^3 s_2 + 15 s_1 s_2^2 + 20 s_1^2 - 2`); the corrected polynomials satisfy the
  exact trace-power identity `trace_pow_five_eq_sum_zonalTable`
  (`erratum_table1_line719_2_2_1`, `erratum_table1_line720_2_1_1_1`,
  `erratum_table1_line722_1_5`).
-/

public section

namespace Papers.arxiv_2410_13558

open Filter Finset Matrix MeasureTheory MvPolynomial
open scoped ENNReal Matrix

/-! ### Section 1: Non-central Wishart normalizing constant and eigenvalue density -/

section WishartDensity

/-- Normalizing constant `c` of the `m × m` nonsingular Wishart density with `n` degrees of
freedom and scale matrix `S`. -/
noncomputable def wishartNormConst (m : ℕ) (n : ℝ) (S : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ((2 : ℝ) ^ ((m : ℝ) * n / 2) *
    Real.pi ^ (((m : ℝ) * ((m : ℝ) - 1)) / 4) *
    (∏ i : Fin m, Real.Gamma ((n + 1 - ((i.1 : ℝ) + 1)) / 2)) *
    S.det ^ (n / 2))⁻¹

theorem wishartNormConst_def (m : ℕ) (n : ℝ) (S : Matrix (Fin m) (Fin m) ℝ) :
    wishartNormConst m n S =
      ((2 : ℝ) ^ ((m : ℝ) * n / 2) *
        Real.pi ^ (((m : ℝ) * ((m : ℝ) - 1)) / 4) *
        (∏ i : Fin m, Real.Gamma ((n + 1 - ((i.1 : ℝ) + 1)) / 2)) *
        S.det ^ (n / 2))⁻¹ := by rfl

/-- Equivalence between `wishartNormConst` and the normalizing prefactor in
`TauCeti.Probability.nonsingularWishartPDFReal` via `TauCeti.multivariateGamma`. -/
theorem wishartNormConst_eq_inv_multivariateGamma (m : ℕ) (n : ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) :
    wishartNormConst m n S =
      ((2 : ℝ) ^ (n * (m : ℝ) / 2) * S.det ^ (n / 2) *
        TauCeti.multivariateGamma m (n / 2))⁻¹ := by
  rw [wishartNormConst_def, TauCeti.multivariateGamma_def]
  have hgam : (∏ i : Fin m, Real.Gamma ((n + 1 - ((i.1 : ℝ) + 1)) / 2)) =
      ∏ i : Fin m, Real.Gamma (n / 2 - (i.1 : ℝ) / 2) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; ring
  rw [hgam]
  congr 1
  rw [mul_comm (n : ℝ) (m : ℝ)]
  ring

/-- Positivity of `wishartNormConst m n S` for positive-definite `S` and `m - 1 < n`. -/
theorem wishartNormConst_pos {m : ℕ} {n : ℝ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (hn : (m : ℝ) - 1 < n) :
    0 < wishartNormConst m n S := by
  rw [wishartNormConst_eq_inv_multivariateGamma]
  refine inv_pos.mpr (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_pos_of_pos hS.det_pos _)) ?_)
  exact TauCeti.multivariateGamma_pos (by linarith)

/-- Orthogonal congruence `U * diagonal l * Uᵀ` with strictly positive eigenvalues `l i > 0`
is positive definite. -/
theorem posDef_orth_conj_diagonal {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) {l : Fin m → ℝ} (hl : ∀ i, 0 < l i) :
    (U * Matrix.diagonal l * Uᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul, mul_assoc]
  · let y : Fin m → ℝ := Uᵀ *ᵥ x
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).1 hU
      have hx0 : x = 0 := by
        calc x = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ x := (one_mulVec x).symm
          _ = (U * Uᵀ) *ᵥ x := by rw [hUU]
          _ = U *ᵥ y := by rw [mulVec_mulVec]
          _ = 0 := by rw [hy0, mulVec_zero]
      exact hx hx0
    have hquad : star x ⬝ᵥ ((U * Matrix.diagonal l * Uᵀ) *ᵥ x) =
        ∑ i : Fin m, l i * (y i) ^ 2 := by
      have h1 : (U * Matrix.diagonal l * Uᵀ) *ᵥ x = U *ᵥ (Matrix.diagonal l *ᵥ y) := by
        simp only [y, mulVec_mulVec, mul_assoc]
      rw [h1, star_trivial, dotProduct_mulVec, ← mulVec_transpose,
        show Uᵀ *ᵥ x = y from rfl, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_diagonal]
      ring
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hl i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ _, mul_pos (hl i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- Evaluation of `TauCeti.Probability.nonsingularWishartPDFReal` at `X = U * diagonal l * Uᵀ`
for `U ∈ O(m)` and positive eigenvalues `l i > 0`. -/
theorem nonsingularWishartPDFReal_orth_diag {m : ℕ} (n : ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {l : Fin m → ℝ} (hl : ∀ i, 0 < l i) :
    let hpos := posDef_orth_conj_diagonal hU hl
    let X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
      ⟨U * Matrix.diagonal l * Uᵀ, hpos.isHermitian⟩
    TauCeti.Probability.nonsingularWishartPDFReal n S X =
      wishartNormConst m n S *
        (∏ i : Fin m, (l i) ^ ((n - (m : ℝ) - 1) / 2)) *
        Real.exp (-(1 / 2 : ℝ) * Matrix.trace (S⁻¹ * (U * Matrix.diagonal l * Uᵀ))) := by
  intro hpos X
  rw [TauCeti.Probability.nonsingularWishartPDFReal_of_posDef n S hpos, div_eq_mul_inv,
    ← wishartNormConst_eq_inv_multivariateGamma]
  have hdet_U : U.det * Uᵀ.det = 1 := by
    rw [← Matrix.det_mul, (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).1 hU, Matrix.det_one]
  have hdet_X : (X : Matrix (Fin m) (Fin m) ℝ).det = ∏ i : Fin m, l i := by
    dsimp only [X]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc U.det * (∏ i : Fin m, l i) * Uᵀ.det = (U.det * Uᵀ.det) * ∏ i : Fin m, l i := by ring
      _ = ∏ i : Fin m, l i := by rw [hdet_U, one_mul]
  have hprod_rpow : ∀ s : Finset (Fin m),
      (∏ i ∈ s, l i) ^ ((n - (m : ℝ) - 1) / 2) =
        ∏ i ∈ s, (l i) ^ ((n - (m : ℝ) - 1) / 2) :=
    fun s ↦ Finset.cons_induction (by simp)
      (fun a s _ ih ↦ by
        rw [Finset.prod_cons, Finset.prod_cons,
          Real.mul_rpow (hl a).le (Finset.prod_nonneg fun i _ ↦ (hl i).le), ih]) s
  rw [hdet_X, hprod_rpow Finset.univ]
  have hexp_eq : -Matrix.trace (S⁻¹ * (X : Matrix (Fin m) (Fin m) ℝ)) / 2 =
      -(1 / 2 : ℝ) * Matrix.trace (S⁻¹ * (U * Matrix.diagonal l * Uᵀ)) := by
    dsimp only [X]; ring
  rw [hexp_eq]
  ring

end WishartDensity

/-! ### Section 2: Wishart exponent trace splitting and termwise Haar integration -/

section WishartTraceExpansion

/-- Inverse of an orthogonally diagonalized matrix `Vᵀ * diagonal lam * V` with nonzero
eigenvalues `lam i ≠ 0`. -/
theorem inv_orth_transpose_mul_diagonal_mul {m : ℕ}
    {V : Matrix (Fin m) (Fin m) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {lam : Fin m → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    (Vᵀ * Matrix.diagonal lam * V)⁻¹ =
      Vᵀ * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * V := by
  have hVVT : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).1 hV
  have hVTV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).1 hV
  refine Matrix.inv_eq_right_inv ?_
  calc (Vᵀ * Matrix.diagonal lam * V) * (Vᵀ * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * V)
      = Vᵀ * (Matrix.diagonal lam * (V * Vᵀ) * Matrix.diagonal (fun i ↦ (lam i)⁻¹)) * V := by
          simp only [mul_assoc]
    _ = Vᵀ * Matrix.diagonal (fun i ↦ lam i * (lam i)⁻¹) * V := by
          rw [hVVT, mul_one, Matrix.diagonal_mul_diagonal]
    _ = Vᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) * V := by
          have hdiag1 : Matrix.diagonal (fun i : Fin m ↦ lam i * (lam i)⁻¹) = 1 := by
            rw [← Matrix.diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (hlam i)
          rw [hdiag1]
    _ = 1 := by rw [mul_one, hVTV]

/-- Wishart exponent trace splitting: for `S = Vᵀ D_λ V` with `V ∈ O(m)`, `Q = V * U`, any
`lam0 ≠ 0`, and `β_i = 1 / lam0 - 1 / lam_i`,
`-(1/2) tr(S⁻¹ U D_l Uᵀ) = -(1/(2 lam0)) ∑ l_i + (1/2) tr(D_β Q D_l Qᵀ)`. -/
theorem wishart_exponent_trace_split {m : ℕ} (lam0 : ℝ) (hlam0 : lam0 ≠ 0)
    {V U : Matrix (Fin m) (Fin m) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {lam : Fin m → ℝ} (hlam : ∀ i, lam i ≠ 0) (l : Fin m → ℝ) :
    let S := Vᵀ * Matrix.diagonal lam * V
    let Q := V * U
    let β : Fin m → ℝ := fun i ↦ 1 / lam0 - 1 / lam i;
    -(1 / 2 : ℝ) * Matrix.trace (S⁻¹ * (U * Matrix.diagonal l * Uᵀ)) =
      -(1 / (2 * lam0)) * (∑ i : Fin m, l i) +
        (1 / 2 : ℝ) * Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ) := by
  intro S Q β
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ := Submonoid.mul_mem _ hV hU
  have hQTQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).1 hQ
  have hinv : S⁻¹ = Vᵀ * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * V :=
    inv_orth_transpose_mul_diagonal_mul hV hlam
  have htr1 : Matrix.trace (S⁻¹ * (U * Matrix.diagonal l * Uᵀ)) =
      Matrix.trace (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Q * Matrix.diagonal l * Qᵀ) := by
    rw [hinv]
    have hmat : (Vᵀ * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * V) * (U * Matrix.diagonal l * Uᵀ) =
        Vᵀ * (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * (V * U) * Matrix.diagonal l * Uᵀ) := by
      simp only [mul_assoc]
    have hQ_rhs :
        (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * (V * U) * Matrix.diagonal l * Uᵀ) * Vᵀ =
          Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Q * Matrix.diagonal l * Qᵀ := by
      dsimp only [Q]
      rw [Matrix.transpose_mul]
      simp only [mul_assoc]
    rw [hmat, Matrix.trace_mul_comm, hQ_rhs]
  have htr2 : Matrix.trace (Matrix.diagonal (fun _ : Fin m ↦ (1 / lam0 : ℝ)) * Q *
      Matrix.diagonal l * Qᵀ) = (1 / lam0) * ∑ i : Fin m, l i := by
    have hdiag_smul : Matrix.diagonal (fun _ : Fin m ↦ (1 / lam0 : ℝ)) =
        (1 / lam0) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
      one_mul, smul_eq_mul, Matrix.trace_mul_comm]
    have hmat2 : Qᵀ * (Q * Matrix.diagonal l) = Matrix.diagonal l := by
      rw [← mul_assoc, hQTQ, one_mul]
    rw [hmat2, Matrix.trace_diagonal]
  have hdiag_sub : Matrix.diagonal β =
      Matrix.diagonal (fun _ : Fin m ↦ (1 / lam0 : ℝ)) -
        Matrix.diagonal (fun i ↦ (lam i)⁻¹) := by
    ext i j; simp [β, Matrix.diagonal_apply, one_div]; split_ifs <;> ring
  have htr_sub : Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ) =
      (1 / lam0) * (∑ i : Fin m, l i) -
        Matrix.trace (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Q * Matrix.diagonal l * Qᵀ) := by
    rw [hdiag_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, htr2]
  rw [htr1, htr_sub]
  field_simp [hlam0]
  ring

/-- Power series expansion of `exp((1/2) tr(D_β Q D_l Qᵀ))`. -/
theorem exp_half_trace_quad_eq_tsum {m : ℕ} (β l : Fin m → ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    Real.exp ((1 / 2 : ℝ) * Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ)) =
      ∑' f : ℕ, (1 / ((f.factorial : ℝ) * 2 ^ f)) *
        (Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ)) ^ f := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun f ↦ ?_
  rw [mul_pow, div_eq_mul_inv, one_div, one_div, inv_pow, mul_inv]
  ring

/-- Termwise orthogonal-group Haar expectation of `exp((1/2) tr(D_β Q D_l Qᵀ))` over `O(m)`. -/
theorem orthHaarExpectation_exp_half_trace_quad (m : ℕ) (β l : Fin m → ℝ) :
    orthHaarExpectation m (fun Q ↦
        Real.exp ((1 / 2 : ℝ) * Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ))) =
      ∑' f : ℕ, (1 / ((f.factorial : ℝ) * 2 ^ f)) *
        orthHaarExpectation m
          (fun Q ↦ (Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ)) ^ f) := by
  let μ := TauCeti.orthogonalGroupMeasure m
  let trQ : Matrix.orthogonalGroup (Fin m) ℝ → ℝ := fun Q ↦
    Matrix.trace (Matrix.diagonal β * (Q : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal l *
      (Q : Matrix (Fin m) (Fin m) ℝ)ᵀ)
  have hcont_sum :
      ∀ (s : Finset (Fin m)) (g : Fin m → Matrix.orthogonalGroup (Fin m) ℝ → ℝ),
        (∀ i ∈ s, Continuous (g i)) → Continuous (fun Q ↦ ∑ i ∈ s, g i Q) :=
    fun s g hg ↦ Finset.cons_induction (by simpa using continuous_const)
      (fun a s _ ih hgs ↦ by
        simp_rw [Finset.sum_cons]
        exact (hgs a (Finset.mem_cons_self a s)).add
          (ih fun i hi ↦ hgs i (Finset.mem_cons_of_mem hi))) s hg
  have htr_cont : Continuous trQ := by
    simp_rw [trQ, trace_diagonal_mul_mul_diagonal_mul_transpose]
    refine hcont_sum Finset.univ
      (fun r Q ↦ ∑ c : Fin m, β r * l c * (Q : Matrix (Fin m) (Fin m) ℝ) r c ^ 2) fun r _ ↦ ?_
    refine hcont_sum Finset.univ
      (fun c Q ↦ β r * l c * (Q : Matrix (Fin m) (Fin m) ℝ) r c ^ 2) fun c _ ↦ ?_
    have hentry : Continuous (fun Q : Matrix.orthogonalGroup (Fin m) ℝ ↦
        (Q : Matrix (Fin m) (Fin m) ℝ) r c) :=
      (continuous_apply c).comp ((continuous_apply r).comp continuous_subtype_val)
    exact continuous_const.mul (hentry.pow 2)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn htr_cont.continuousOn
  let M : ℝ := max C 0
  have hbound_tr : ∀ Q : Matrix.orthogonalGroup (Fin m) ℝ, |trQ Q| ≤ M := fun Q ↦
    (hC Q (Set.mem_univ Q)).trans (le_max_left C 0)
  let term : ℕ → Matrix.orthogonalGroup (Fin m) ℝ → ℝ := fun f Q ↦
    (1 / ((f.factorial : ℝ) * 2 ^ f)) * (trQ Q) ^ f
  have hint_term : ∀ f : ℕ, Integrable (term f) μ := fun f ↦
    (continuous_const.mul (htr_cont.pow f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm_le : ∀ (f : ℕ) (Q : Matrix.orthogonalGroup (Fin m) ℝ),
      ‖term f Q‖ ≤ (M / 2) ^ f / (f.factorial : ℝ) := fun f Q ↦ by
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (one_div_pos.mpr (by positivity))]
    have hpow_le : |trQ Q| ^ f ≤ M ^ f := pow_le_pow_left₀ (abs_nonneg _) (hbound_tr Q) f
    calc (1 / ((f.factorial : ℝ) * 2 ^ f)) * |trQ Q| ^ f
        ≤ (1 / ((f.factorial : ℝ) * 2 ^ f)) * M ^ f :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (M / 2) ^ f / (f.factorial : ℝ) := by
          rw [div_pow]; ring
  have hsum_norm :
      Summable (fun f : ℕ ↦ ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ, ‖term f Q‖ ∂μ) := by
    refine Summable.of_nonneg_of_le
      (fun f ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun f ↦ ?_)
      ((Real.summable_pow_div_factorial (M / 2)).mul_left (μ.real Set.univ))
    calc (∫ Q : Matrix.orthogonalGroup (Fin m) ℝ, ‖term f Q‖ ∂μ)
        ≤ ∫ _ : Matrix.orthogonalGroup (Fin m) ℝ, ((M / 2) ^ f / (f.factorial : ℝ)) ∂μ :=
          integral_mono (hint_term f).norm (integrable_const _) (hnorm_le f)
      _ = μ.real Set.univ * ((M / 2) ^ f / (f.factorial : ℝ)) := by
          rw [integral_const, smul_eq_mul]
  have hint_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hint_term hsum_norm
  simp_rw [orthHaarExpectation_def, exp_half_trace_quad_eq_tsum]
  change (TauCeti.orthogonalGroupVolume m)⁻¹ *
      ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ, (∑' f : ℕ, term f Q) ∂μ =
    ∑' f : ℕ, (1 / ((f.factorial : ℝ) * 2 ^ f)) *
      ((TauCeti.orthogonalGroupVolume m)⁻¹ *
        ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ, (trQ Q) ^ f ∂μ)
  rw [← hint_tsum, ← tsum_mul_left]
  refine tsum_congr fun f ↦ ?_
  dsimp only [term]
  rw [integral_const_mul]
  ring

/-- Full double-monomial series expansion of the Wishart orthogonal-group integral
`𝔼_{Q ∈ O(m)}[exp((1/2) tr(D_β Q D_l Qᵀ))]`. -/
theorem orthHaarExpectation_exp_half_trace_quad_eq_tsum_msymm (m : ℕ) (β l : Fin m → ℝ) :
    orthHaarExpectation m (fun Q ↦
        Real.exp ((1 / 2 : ℝ) * Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ))) =
      ∑' f : ℕ, (1 / ((f.factorial : ℝ) * 2 ^ f)) *
        ∑ μ : f.Partition, ∑ ν : f.Partition,
          orthMomentPartitionCoeff m f μ ν *
            MvPolynomial.aeval β (MvPolynomial.msymm (Fin m) ℝ μ) *
            MvPolynomial.aeval l (MvPolynomial.msymm (Fin m) ℝ ν) := by
  rw [orthHaarExpectation_exp_half_trace_quad]
  refine tsum_congr fun f ↦ ?_
  rw [orthHaarExpectation_trace_pow_eq_sum_msymm]

/-- Counterexample showing that for `S = Vᵀ D_λ V`, substituting `Q_wrong = Vᵀ U` instead of
`Q = V U` fails to satisfy the Wishart exponent trace splitting identity. -/
theorem erratum_line631_Q_transpose_counterexample :
    let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
    let U : Matrix (Fin 3) (Fin 3) ℝ := 1
    let lam : Fin 3 → ℝ := ![1, 2, 4]
    let l : Fin 3 → ℝ := ![1, 0, 0]
    let β : Fin 3 → ℝ := fun i ↦ 1 / 1 - 1 / lam i
    let S := Vᵀ * Matrix.diagonal lam * V
    let Q_wrong := Vᵀ * U;
    -(1 / 2 : ℝ) * Matrix.trace (S⁻¹ * (U * Matrix.diagonal l * Uᵀ)) ≠
      -(1 / (2 * 1)) * (∑ i : Fin 3, l i) +
        (1 / 2 : ℝ) *
          Matrix.trace (Matrix.diagonal β * Q_wrong * Matrix.diagonal l * Q_wrongᵀ) := by
  intro V U lam l β S Q_wrong
  have hV : V ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
  have hinv := inv_orth_transpose_mul_diagonal_mul hV (lam := lam)
    (fun i ↦ by fin_cases i <;> norm_num [lam])
  dsimp only [S, Q_wrong, U, β]
  rw [hinv]
  simp [V, lam, l, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

/-- Multiplying the exponential Taylor coefficient `1 / (f! 2^f)` (line 640) by the Eq. (1.2)
trace-power conversion factor `2^f f! / (2f)!` yields the exact zonal-series prefactor
`1 / (2f)!` appearing on line 644 of `inventiones.tex` (up to parenthesis placement `(2 f!)`). -/
theorem wishart_zonal_series_prefactor (f : ℕ) :
    (1 / ((f.factorial : ℝ) * 2 ^ f)) *
      ((2 : ℝ) ^ f * (f.factorial : ℝ) / ((2 * f).factorial : ℝ)) =
    1 / ((2 * f).factorial : ℝ) := by
  have hne : ((f.factorial : ℝ) * 2 ^ f) ≠ 0 := by positivity
  field_simp [hne]

/-- For every `m ≥ 1`, the characteristic manifold volume `characteristicManifoldVol m` differs
strictly from the line-644 prefactor `π^{m(m+1)/2} / ∏_{i=1}^m Γ((m + 1 - i)/2)` (which prints
`π^{m(m+1)/2}` in place of `π^{m(m+1)/4}`; at `m = 1`, `characteristicManifoldVol 1 = 1` whereas
the printed prefactor equals `π / Γ(1/2) = √π`). -/
theorem erratum_line644_characteristic_manifold_vol {m : ℕ} (hm : 1 ≤ m) :
    characteristicManifoldVol m ≠
      Real.pi ^ (((m : ℝ) * (m + 1)) / 2) /
        ∏ i ∈ Finset.Icc 1 m, Real.Gamma (((m : ℝ) + 1 - (i : ℝ)) / 2) := by
  rw [characteristicManifoldVol_def]
  have hprod_eq :
      (∏ i ∈ Finset.Icc 1 m, Real.Gamma (((m + 1 - i : ℕ) : ℝ) / 2)) =
        ∏ i ∈ Finset.Icc 1 m, Real.Gamma (((m : ℝ) + 1 - (i : ℝ)) / 2) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have him : i ≤ m + 1 := by
      have := (Finset.mem_Icc.mp hi).2
      omega
    rw [Nat.cast_sub him, Nat.cast_add, Nat.cast_one]
  rw [hprod_eq]
  have hprod_pos :
      0 < ∏ i ∈ Finset.Icc 1 m, Real.Gamma (((m : ℝ) + 1 - (i : ℝ)) / 2) := by
    refine Finset.prod_pos fun i hi ↦ Real.Gamma_pos_of_pos ?_
    have him : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2
    linarith
  have hexp_lt : ((m : ℝ) * (m + 1)) / 4 < ((m : ℝ) * (m + 1)) / 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hpow_lt :
      Real.pi ^ (((m : ℝ) * (m + 1)) / 4) < Real.pi ^ (((m : ℝ) * (m + 1)) / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by linarith [Real.two_le_pi]) hexp_lt
  exact (div_lt_div_of_pos_right hpow_lt hprod_pos).ne

end WishartTraceExpansion

/-! ### Section 3: Zonal polynomials up to `f = 6` degrees -/

section AppendixTable

/-- Helper constructing a `Nat.Partition f` from a `List ℕ` of positive parts summing to `f`. -/
def mkPartition (f : ℕ) (parts : List ℕ) (hsum : parts.sum = f) : f.Partition :=
  Nat.Partition.ofSums f (parts : Multiset ℕ) (by simpa using hsum)

theorem mkPartition_def (f : ℕ) (parts : List ℕ) (hsum : parts.sum = f) :
    mkPartition f parts hsum =
      Nat.Partition.ofSums f (parts : Multiset ℕ) (by simpa using hsum) := by rfl

private lemma sort_parts_mkPartition (f : ℕ) (L : List ℕ) (hsum : L.sum = f)
    (hpos : ∀ x ∈ L, x ≠ 0) (hsorted : L.Pairwise (· ≥ ·)) :
    (mkPartition f L hsum).parts.sort (· ≥ ·) = L := by
  have hparts : (mkPartition f L hsum).parts = (L : Multiset ℕ) := by
    change Multiset.filter (· ≠ 0) (L : Multiset ℕ) = (L : Multiset ℕ)
    exact Multiset.filter_eq_self.mpr fun x hx ↦ hpos x (Multiset.mem_coe.mp hx)
  rw [hparts]
  exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hsorted
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))

private def hookProdFormula (L : List ℕ) : ℕ :=
  ∏ r ∈ (Finset.range L.length).attach,
    ∏ c ∈ (Finset.range (L.getD r.1 0)).attach,
      ((L.getD r.1 0 - c.1) + (L.filter (fun p ↦ c.1 < p)).length - (r.1 + 1))

private lemma chi2kOne_mkPartition {f : ℕ} {L : List ℕ} {q : ℚ} (hsum : L.sum = f)
    (hpos : ∀ x ∈ L, x ≠ 0) (hsorted : L.Pairwise (· ≥ ·))
    (hne : hookProdFormula (L.map (2 * ·)) ≠ 0)
    (hhk : q.num.toNat * hookProdFormula (L.map (2 * ·)) = (2 * f).factorial)
    (hq : (q.num.toNat : ℚ) = q) :
    chi2kOne (mkPartition f L hsum) = q := by
  rw [chi2kOne_def, sort_parts_mkPartition f L hsum hpos hsorted, hookLengthProd_def]
  change ((2 * f).factorial : ℚ) / (hookProdFormula (L.map (2 * ·)) : ℚ) = q
  rw [← hq]
  have hhk_q : (q.num.toNat : ℚ) * (hookProdFormula (L.map (2 * ·)) : ℚ) =
      ((2 * f).factorial : ℚ) := by exact_mod_cast hhk
  exact (div_eq_iff (Nat.cast_ne_zero.mpr hne)).mpr hhk_q.symm

/-- The 1 partition `(1)` of `f = 1`. -/
def partDeg1 : Fin 1 → (1 : ℕ).Partition
  | 0 => mkPartition 1 [1] rfl

/-- The 2 partitions `(2), (1^2)` of `f = 2`. -/
def partDeg2 : Fin 2 → (2 : ℕ).Partition
  | 0 => mkPartition 2 [2] rfl
  | 1 => mkPartition 2 [1, 1] rfl

/-- The 3 partitions `(3), (21), (1^3)` of `f = 3`. -/
def partDeg3 : Fin 3 → (3 : ℕ).Partition
  | 0 => mkPartition 3 [3] rfl
  | 1 => mkPartition 3 [2, 1] rfl
  | 2 => mkPartition 3 [1, 1, 1] rfl

/-- The 5 partitions `(4), (31), (2^2), (21^2), (1^4)` of `f = 4`. -/
def partDeg4 : Fin 5 → (4 : ℕ).Partition
  | 0 => mkPartition 4 [4] rfl
  | 1 => mkPartition 4 [3, 1] rfl
  | 2 => mkPartition 4 [2, 2] rfl
  | 3 => mkPartition 4 [2, 1, 1] rfl
  | 4 => mkPartition 4 [1, 1, 1, 1] rfl

/-- The 7 partitions `(5), (41), (32), (31^2), (2^2 1), (21^3), (1^5)` of `f = 5`. -/
def partDeg5 : Fin 7 → (5 : ℕ).Partition
  | 0 => mkPartition 5 [5] rfl
  | 1 => mkPartition 5 [4, 1] rfl
  | 2 => mkPartition 5 [3, 2] rfl
  | 3 => mkPartition 5 [3, 1, 1] rfl
  | 4 => mkPartition 5 [2, 2, 1] rfl
  | 5 => mkPartition 5 [2, 1, 1, 1] rfl
  | 6 => mkPartition 5 [1, 1, 1, 1, 1] rfl

/-- The 11 partitions `(6), (51), (42), (41^2), (3^2), (321), (31^3), (2^3), (2^2 1^2),
(21^4), (1^6)` of `f = 6`. -/
def partDeg6 : Fin 11 → (6 : ℕ).Partition
  | 0 => mkPartition 6 [6] rfl
  | 1 => mkPartition 6 [5, 1] rfl
  | 2 => mkPartition 6 [4, 2] rfl
  | 3 => mkPartition 6 [4, 1, 1] rfl
  | 4 => mkPartition 6 [3, 3] rfl
  | 5 => mkPartition 6 [3, 2, 1] rfl
  | 6 => mkPartition 6 [3, 1, 1, 1] rfl
  | 7 => mkPartition 6 [2, 2, 2] rfl
  | 8 => mkPartition 6 [2, 2, 1, 1] rfl
  | 9 => mkPartition 6 [2, 1, 1, 1, 1] rfl
  | 10 => mkPartition 6 [1, 1, 1, 1, 1, 1] rfl

/-- Explicit power-sum formula for `Z_κ(A)` at `f = 1` in `n` variables. -/
noncomputable def zonalTablePoly1 (n : ℕ) : Fin 1 → MvPolynomial (Fin n) ℝ
  | 0 => MvPolynomial.psum (Fin n) ℝ 1

/-- Explicit power-sum formula for `Z_κ(A)` at `f = 2` in `n` variables. -/
noncomputable def zonalTablePoly2 (n : ℕ) : Fin 2 → MvPolynomial (Fin n) ℝ :=
  let s₁ := MvPolynomial.psum (Fin n) ℝ 1
  let s₂ := MvPolynomial.psum (Fin n) ℝ 2
  fun
  | 0 => s₁ ^ 2 + 2 * s₂
  | 1 => s₁ ^ 2 - s₂

/-- Explicit power-sum formula for `Z_κ(A)` at `f = 3` in `n` variables. -/
noncomputable def zonalTablePoly3 (n : ℕ) : Fin 3 → MvPolynomial (Fin n) ℝ :=
  let s₁ := MvPolynomial.psum (Fin n) ℝ 1
  let s₂ := MvPolynomial.psum (Fin n) ℝ 2
  let s₃ := MvPolynomial.psum (Fin n) ℝ 3
  fun
  | 0 => s₁ ^ 3 + 6 * s₁ * s₂ + 8 * s₃
  | 1 => s₁ ^ 3 + s₁ * s₂ - 2 * s₃
  | 2 => s₁ ^ 3 - 3 * s₁ * s₂ + 2 * s₃

/-- Explicit power-sum formula for `Z_κ(A)` at `f = 4` in `n` variables. -/
noncomputable def zonalTablePoly4 (n : ℕ) : Fin 5 → MvPolynomial (Fin n) ℝ :=
  let s₁ := MvPolynomial.psum (Fin n) ℝ 1
  let s₂ := MvPolynomial.psum (Fin n) ℝ 2
  let s₃ := MvPolynomial.psum (Fin n) ℝ 3
  let s₄ := MvPolynomial.psum (Fin n) ℝ 4
  fun
  | 0 => s₁ ^ 4 + 12 * s₁ ^ 2 * s₂ + 12 * s₂ ^ 2 + 32 * s₁ * s₃ + 48 * s₄
  | 1 => s₁ ^ 4 + 5 * s₁ ^ 2 * s₂ - 2 * s₂ ^ 2 + 4 * s₁ * s₃ - 8 * s₄
  | 2 => s₁ ^ 4 + 2 * s₁ ^ 2 * s₂ + 7 * s₂ ^ 2 - 8 * s₁ * s₃ - 2 * s₄
  | 3 => s₁ ^ 4 - s₁ ^ 2 * s₂ - 2 * s₂ ^ 2 - 2 * s₁ * s₃ + 4 * s₄
  | 4 => s₁ ^ 4 - 6 * s₁ ^ 2 * s₂ + 3 * s₂ ^ 2 + 8 * s₁ * s₃ - 6 * s₄

/-- Explicit power-sum formula for `Z_κ(A)` at `f = 5` in `n` variables with the typographical
truncations in the last three rows restored. -/
noncomputable def zonalTablePoly5 (n : ℕ) : Fin 7 → MvPolynomial (Fin n) ℝ :=
  let s₁ := MvPolynomial.psum (Fin n) ℝ 1
  let s₂ := MvPolynomial.psum (Fin n) ℝ 2
  let s₃ := MvPolynomial.psum (Fin n) ℝ 3
  let s₄ := MvPolynomial.psum (Fin n) ℝ 4
  let s₅ := MvPolynomial.psum (Fin n) ℝ 5
  fun
  | 0 => s₁ ^ 5 + 20 * s₁ ^ 3 * s₂ + 60 * s₁ * s₂ ^ 2 + 80 * s₁ ^ 2 * s₃ +
      160 * s₂ * s₃ + 240 * s₁ * s₄ + 384 * s₅
  | 1 => s₁ ^ 5 + 11 * s₁ ^ 3 * s₂ + 6 * s₁ * s₂ ^ 2 + 26 * s₁ ^ 2 * s₃ -
      20 * s₂ * s₃ + 24 * s₁ * s₄ - 48 * s₅
  | 2 => s₁ ^ 5 + 6 * s₁ ^ 3 * s₂ + 11 * s₁ * s₂ ^ 2 - 4 * s₁ ^ 2 * s₃ +
      20 * s₂ * s₃ - 26 * s₁ * s₄ - 8 * s₅
  | 3 => s₁ ^ 5 + 3 * s₁ ^ 3 * s₂ - 10 * s₁ * s₂ ^ 2 + 2 * s₁ ^ 2 * s₃ -
      4 * s₂ * s₃ - 8 * s₁ * s₄ + 16 * s₅
  | 4 => s₁ ^ 5 + 5 * s₁ * s₂ ^ 2 - 10 * s₁ ^ 2 * s₃ - 10 * s₂ * s₃ +
      10 * s₁ * s₄ + 4 * s₅
  | 5 => s₁ ^ 5 - 4 * s₁ ^ 3 * s₂ - 3 * s₁ * s₂ ^ 2 + 2 * s₁ ^ 2 * s₃ +
      10 * s₂ * s₃ + 6 * s₁ * s₄ - 12 * s₅
  | 6 => s₁ ^ 5 - 10 * s₁ ^ 3 * s₂ + 15 * s₁ * s₂ ^ 2 + 20 * s₁ ^ 2 * s₃ -
      20 * s₂ * s₃ - 30 * s₁ * s₄ + 24 * s₅

/-- Explicit power-sum formula for `Z_κ(A)` at `f = 6` in `n` variables. -/
noncomputable def zonalTablePoly6 (n : ℕ) : Fin 11 → MvPolynomial (Fin n) ℝ :=
  let s₁ := MvPolynomial.psum (Fin n) ℝ 1
  let s₂ := MvPolynomial.psum (Fin n) ℝ 2
  let s₃ := MvPolynomial.psum (Fin n) ℝ 3
  let s₄ := MvPolynomial.psum (Fin n) ℝ 4
  let s₅ := MvPolynomial.psum (Fin n) ℝ 5
  let s₆ := MvPolynomial.psum (Fin n) ℝ 6
  fun
  | 0 => s₁ ^ 6 + 30 * s₁ ^ 4 * s₂ + 180 * s₁ ^ 2 * s₂ ^ 2 + 160 * s₁ ^ 3 * s₃ +
      120 * s₂ ^ 3 + 960 * s₁ * s₂ * s₃ + 720 * s₁ ^ 2 * s₄ + 640 * s₃ ^ 2 +
      1440 * s₂ * s₄ + 2304 * s₁ * s₅ + 3840 * s₆
  | 1 => s₁ ^ 6 + 19 * s₁ ^ 4 * s₂ + 48 * s₁ ^ 2 * s₂ ^ 2 + 72 * s₁ ^ 3 * s₃ -
      12 * s₂ ^ 3 + 80 * s₁ * s₂ * s₃ + 192 * s₁ ^ 2 * s₄ - 64 * s₃ ^ 2 -
      144 * s₂ * s₄ + 192 * s₁ * s₅ - 384 * s₆
  | 2 => s₁ ^ 6 + 12 * s₁ ^ 4 * s₂ + 27 * s₁ ^ 2 * s₂ ^ 2 + 16 * s₁ ^ 3 * s₃ +
      30 * s₂ ^ 3 + 24 * s₁ * s₂ * s₃ - 18 * s₁ ^ 2 * s₄ - 8 * s₃ ^ 2 +
      108 * s₂ * s₄ - 144 * s₁ * s₅ - 48 * s₆
  | 3 => s₁ ^ 6 + 9 * s₁ ^ 4 * s₂ - 12 * s₁ ^ 2 * s₂ ^ 2 + 22 * s₁ ^ 3 * s₃ -
      12 * s₂ ^ 3 - 60 * s₁ * s₂ * s₃ + 12 * s₁ ^ 2 * s₄ + 16 * s₃ ^ 2 -
      24 * s₂ * s₄ - 48 * s₁ * s₅ + 96 * s₆
  | 4 => s₁ ^ 6 + 9 * s₁ ^ 4 * s₂ + 33 * s₁ ^ 2 * s₂ ^ 2 - 8 * s₁ ^ 3 * s₃ -
      27 * s₂ ^ 3 + 120 * s₁ * s₂ * s₃ - 78 * s₁ ^ 2 * s₄ + 136 * s₃ ^ 2 -
      114 * s₂ * s₄ - 48 * s₁ * s₅ - 24 * s₆
  | 5 => s₁ ^ 6 + 4 * s₁ ^ 4 * s₂ + 3 * s₁ ^ 2 * s₂ ^ 2 - 8 * s₁ ^ 3 * s₃ -
      2 * s₂ ^ 3 + 0 * s₁ * s₂ * s₃ - 18 * s₁ ^ 2 * s₄ - 24 * s₃ ^ 2 -
      4 * s₂ * s₄ + 32 * s₁ * s₅ + 16 * s₆
  | 6 => s₁ ^ 6 + 0 * s₁ ^ 4 * s₂ - 21 * s₁ ^ 2 * s₂ ^ 2 + 4 * s₁ ^ 3 * s₃ +
      6 * s₂ ^ 3 + 12 * s₁ * s₂ * s₃ - 6 * s₁ ^ 2 * s₄ + 16 * s₃ ^ 2 +
      12 * s₂ * s₄ + 24 * s₁ * s₅ - 48 * s₆
  | 7 => s₁ ^ 6 + 0 * s₁ ^ 4 * s₂ + 15 * s₁ ^ 2 * s₂ ^ 2 - 20 * s₁ ^ 3 * s₃ +
      30 * s₂ ^ 3 - 60 * s₁ * s₂ * s₃ + 30 * s₁ ^ 2 * s₄ + 40 * s₃ ^ 2 -
      60 * s₂ * s₄ + 24 * s₁ * s₅ + 0 * s₆
  | 8 => s₁ ^ 6 - 3 * s₁ ^ 4 * s₂ + 3 * s₁ ^ 2 * s₂ ^ 2 - 8 * s₁ ^ 3 * s₃ -
      9 * s₂ ^ 3 + 0 * s₁ * s₂ * s₃ + 24 * s₁ ^ 2 * s₄ + 4 * s₃ ^ 2 +
      24 * s₂ * s₄ - 24 * s₁ * s₅ - 12 * s₆
  | 9 => s₁ ^ 6 - 8 * s₁ ^ 4 * s₂ + 3 * s₁ ^ 2 * s₂ ^ 2 + 12 * s₁ ^ 3 * s₃ +
      6 * s₂ ^ 3 + 20 * s₁ * s₂ * s₃ - 6 * s₁ ^ 2 * s₄ - 16 * s₃ ^ 2 -
      36 * s₂ * s₄ - 24 * s₁ * s₅ + 48 * s₆
  | 10 => s₁ ^ 6 - 15 * s₁ ^ 4 * s₂ + 45 * s₁ ^ 2 * s₂ ^ 2 + 40 * s₁ ^ 3 * s₃ -
      15 * s₂ ^ 3 - 120 * s₁ * s₂ * s₃ - 90 * s₁ ^ 2 * s₄ + 40 * s₃ ^ 2 +
      90 * s₂ * s₄ + 144 * s₁ * s₅ - 120 * s₆

/-- Tabulated values of `χ_{2κ}(1)` for `f = 1`. -/
def chi2kTable1 : Fin 1 → ℚ
  | 0 => 1

/-- Tabulated values of `χ_{2κ}(1)` for `f = 2`. -/
def chi2kTable2 : Fin 2 → ℚ
  | 0 => 1
  | 1 => 2

/-- Tabulated values of `χ_{2κ}(1)` for `f = 3`. -/
def chi2kTable3 : Fin 3 → ℚ
  | 0 => 1
  | 1 => 9
  | 2 => 5

/-- Tabulated values of `χ_{2κ}(1)` for `f = 4`. -/
def chi2kTable4 : Fin 5 → ℚ
  | 0 => 1
  | 1 => 20
  | 2 => 14
  | 3 => 56
  | 4 => 14

/-- Tabulated values of `χ_{2κ}(1)` for `f = 5`. -/
def chi2kTable5 : Fin 7 → ℚ
  | 0 => 1
  | 1 => 35
  | 2 => 90
  | 3 => 225
  | 4 => 252
  | 5 => 300
  | 6 => 42

/-- Tabulated values of `χ_{2κ}(1)` for `f = 6`. -/
def chi2kTable6 : Fin 11 → ℚ
  | 0 => 1
  | 1 => 54
  | 2 => 275
  | 3 => 616
  | 4 => 132
  | 5 => 2673
  | 6 => 1925
  | 7 => 462
  | 8 => 2640
  | 9 => 1485
  | 10 => 132

/-- Exact match between `chi2kOne` and `chi2kTable1` for `f = 1`. -/
theorem chi2kOne_eq_table1 (i : Fin 1) : chi2kOne (partDeg1 i) = chi2kTable1 i := by
  fin_cases i
  dsimp only [partDeg1, chi2kTable1]
  exact chi2kOne_mkPartition _ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact match between `chi2kOne` and `chi2kTable2` for `f = 2`. -/
theorem chi2kOne_eq_table2 (i : Fin 2) : chi2kOne (partDeg2 i) = chi2kTable2 i := by
  fin_cases i <;>
    { dsimp only [partDeg2, chi2kTable2]
      exact chi2kOne_mkPartition _ (by decide) (by decide) (by decide) (by decide) (by decide) }

/-- Exact match between `chi2kOne` and `chi2kTable3` for `f = 3`. -/
theorem chi2kOne_eq_table3 (i : Fin 3) : chi2kOne (partDeg3 i) = chi2kTable3 i := by
  fin_cases i <;>
    { dsimp only [partDeg3, chi2kTable3]
      exact chi2kOne_mkPartition _ (by decide) (by decide) (by decide) (by decide) (by decide) }

/-- Exact match between `chi2kOne` and `chi2kTable4` for `f = 4`. -/
theorem chi2kOne_eq_table4 (i : Fin 5) : chi2kOne (partDeg4 i) = chi2kTable4 i := by
  fin_cases i <;>
    { dsimp only [partDeg4, chi2kTable4]
      exact chi2kOne_mkPartition _ (by decide) (by decide) (by decide) (by decide) (by decide) }

/-- Exact match between `chi2kOne` and `chi2kTable5` for `f = 5`. -/
theorem chi2kOne_eq_table5 (i : Fin 7) : chi2kOne (partDeg5 i) = chi2kTable5 i := by
  fin_cases i <;>
    { dsimp only [partDeg5, chi2kTable5]
      exact chi2kOne_mkPartition _ (by decide) (by decide) (by decide) (by decide) (by decide) }

/-- Exact match between `chi2kOne` and `chi2kTable6` for `f = 6`. -/
theorem chi2kOne_eq_table6 (i : Fin 11) : chi2kOne (partDeg6 i) = chi2kTable6 i := by
  fin_cases i <;>
    { dsimp only [partDeg6, chi2kTable6]
      exact chi2kOne_mkPartition _ (by decide) (by decide) (by decide) (by decide) (by decide) }

/-- Trace-power decomposition identity for `f = 1` across all `n : ℕ`. -/
theorem trace_pow_one_eq_sum_zonalTable (n : ℕ) :
    (((2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ)) / ((2 * 1).factorial : ℝ)) •
      ∑ i : Fin 1, (chi2kTable1 i : ℝ) • zonalTablePoly1 n i =
    (MvPolynomial.psum (Fin n) ℝ 1) ^ 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, chi2kTable1, zonalTablePoly1]
  norm_num

/-- Trace-power decomposition identity for `f = 2` across all `n : ℕ`. -/
theorem trace_pow_two_eq_sum_zonalTable (n : ℕ) :
    (((2 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ)) / ((2 * 2).factorial : ℝ)) •
      ∑ i : Fin 2, (chi2kTable2 i : ℝ) • zonalTablePoly2 n i =
    (MvPolynomial.psum (Fin n) ℝ 1) ^ 2 := by
  have hsum : (∑ i : Fin 2, (chi2kTable2 i : ℝ) • zonalTablePoly2 n i) =
      (3 : ℝ) • (MvPolynomial.psum (Fin n) ℝ 1) ^ 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue,
      chi2kTable2, zonalTablePoly2]
    norm_num [Algebra.smul_def]
    simp only [map_ofNat]
    ring
  rw [hsum, smul_smul]
  norm_num

/-- Trace-power decomposition identity for `f = 3` across all `n : ℕ`. -/
theorem trace_pow_three_eq_sum_zonalTable (n : ℕ) :
    (((2 : ℝ) ^ 3 * ((3 : ℕ).factorial : ℝ)) / ((2 * 3).factorial : ℝ)) •
      ∑ i : Fin 3, (chi2kTable3 i : ℝ) • zonalTablePoly3 n i =
    (MvPolynomial.psum (Fin n) ℝ 1) ^ 3 := by
  have hsum : (∑ i : Fin 3, (chi2kTable3 i : ℝ) • zonalTablePoly3 n i) =
      (15 : ℝ) • (MvPolynomial.psum (Fin n) ℝ 1) ^ 3 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue,
      chi2kTable3, zonalTablePoly3]
    norm_num [Algebra.smul_def]
    simp only [map_ofNat]
    ring
  rw [hsum, smul_smul]
  norm_num

/-- Trace-power decomposition identity for `f = 4` across all `n : ℕ`. -/
theorem trace_pow_four_eq_sum_zonalTable (n : ℕ) :
    (((2 : ℝ) ^ 4 * ((4 : ℕ).factorial : ℝ)) / ((2 * 4).factorial : ℝ)) •
      ∑ i : Fin 5, (chi2kTable4 i : ℝ) • zonalTablePoly4 n i =
    (MvPolynomial.psum (Fin n) ℝ 1) ^ 4 := by
  have hsum : (∑ i : Fin 5, (chi2kTable4 i : ℝ) • zonalTablePoly4 n i) =
      (105 : ℝ) • (MvPolynomial.psum (Fin n) ℝ 1) ^ 4 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue,
      chi2kTable4, zonalTablePoly4]
    norm_num [Algebra.smul_def]
    simp only [map_ofNat]
    ring
  rw [hsum, smul_smul]
  norm_num

/-- Trace-power decomposition identity for `f = 5` across all `n : ℕ` using the restored
degree-`5` polynomials. -/
theorem trace_pow_five_eq_sum_zonalTable (n : ℕ) :
    (((2 : ℝ) ^ 5 * ((5 : ℕ).factorial : ℝ)) / ((2 * 5).factorial : ℝ)) •
      ∑ i : Fin 7, (chi2kTable5 i : ℝ) • zonalTablePoly5 n i =
    (MvPolynomial.psum (Fin n) ℝ 1) ^ 5 := by
  have hsum : (∑ i : Fin 7, (chi2kTable5 i : ℝ) • zonalTablePoly5 n i) =
      (945 : ℝ) • (MvPolynomial.psum (Fin n) ℝ 1) ^ 5 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue,
      chi2kTable5, zonalTablePoly5]
    norm_num [Algebra.smul_def]
    simp only [map_ofNat]
    ring
  rw [hsum, smul_smul]
  norm_num

/-- Trace-power decomposition identity for `f = 6` across all `n : ℕ`. -/
theorem trace_pow_six_eq_sum_zonalTable (n : ℕ) :
    (((2 : ℝ) ^ 6 * ((6 : ℕ).factorial : ℝ)) / ((2 * 6).factorial : ℝ)) •
      ∑ i : Fin 11, (chi2kTable6 i : ℝ) • zonalTablePoly6 n i =
    (MvPolynomial.psum (Fin n) ℝ 1) ^ 6 := by
  have hsum : (∑ i : Fin 11, (chi2kTable6 i : ℝ) • zonalTablePoly6 n i) =
      (10395 : ℝ) • (MvPolynomial.psum (Fin n) ℝ 1) ^ 6 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue,
      chi2kTable6, zonalTablePoly6]
    norm_num [Algebra.smul_def]
    simp only [map_ofNat]
    ring
  rw [hsum, smul_smul]
  norm_num

/-- Agreement between the recursive zonal polynomial `zonalPoly n 1` and `zonalTablePoly1 n`. -/
theorem zonalPoly_eq_zonalTablePoly1 (n : ℕ) (i : Fin 1) :
    zonalPoly n 1 (partDeg1 i) = zonalTablePoly1 n i := by
  fin_cases i
  change zonalPoly n 1 (partDeg1 0) = zonalTablePoly1 n 0
  rw [zonalPoly_one_eq_psum]
  rfl

/-- At `m = 2`, `f = 1` (`κ = partDeg1 0`), `β = ![1, 0]`, and `l = ![2, 3]`, the orthogonal
Haar expectation `𝔼_{Q ∈ O(2)}[tr(D_β Q D_l Qᵀ)]` equals `Z_{(1)}(β) Z_{(1)}(l) / Z_{(1)}(I_2) =
5 / 2`, whereas placing `Z_{(1)}(l)` in the denominator with `D(3, 0) / D(1, 0) = 3` gives `3 ≠
5 / 2` and fails across positive latent roots `l'` for `weylDim 2 ![2, 0]`. -/
theorem erratum_line644_denominator_zonal_I :
    let β : Fin 2 → ℝ := ![1, 0]
    let l : Fin 2 → ℝ := ![2, 3]
    let Z₁ : MvPolynomial (Fin 2) ℝ := zonalPoly 2 1 (partDeg1 0)
    orthHaarExpectation 2
        (fun Q ↦ Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ)) =
      (MvPolynomial.aeval β Z₁ * MvPolynomial.aeval l Z₁) /
        MvPolynomial.aeval (fun _ : Fin 2 ↦ (1 : ℝ)) Z₁ ∧
    orthHaarExpectation 2
        (fun Q ↦ Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ)) = 5 / 2 ∧
    ((vandermondeDiff 2 ![3, 0] / vandermondeDiff 2 ![1, 0] : ℝ) /
        MvPolynomial.aeval l Z₁) * MvPolynomial.aeval β Z₁ * MvPolynomial.aeval l Z₁ = 3 ∧
    ¬ (∀ l' : Fin 2 → ℝ, (∀ i, 0 < l' i) →
        orthHaarExpectation 2
          (fun Q ↦ Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l' * Qᵀ)) =
        ((weylDim 2 ![2, 0] : ℝ) / MvPolynomial.aeval l' Z₁) *
          MvPolynomial.aeval β Z₁ * MvPolynomial.aeval l' Z₁) := by
  intro β l Z₁
  have hexp : ∀ l' : Fin 2 → ℝ,
      orthHaarExpectation 2
        (fun Q ↦ Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l' * Qᵀ)) =
      (l' 0 + l' 1) / 2 := fun l' ↦ by
    have htr : (fun Q : Matrix (Fin 2) (Fin 2) ℝ ↦
        Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l' * Qᵀ)) =
        fun Q ↦ l' 0 * Q 0 0 ^ 2 + l' 1 * Q 0 1 ^ 2 := by
      ext Q
      rw [trace_diagonal_mul_mul_diagonal_mul_transpose, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [β]
    rw [htr, orthHaarExpectation_add 2 (by fun_prop) (by fun_prop),
      orthHaarExpectation_smul, orthHaarExpectation_smul,
      orthHaarExpectation_entry_sq (by omega) 0 0,
      orthHaarExpectation_entry_sq (by omega) 0 1]
    ring
  have haeval : ∀ x : Fin 2 → ℝ, MvPolynomial.aeval x Z₁ = x 0 + x 1 := fun x ↦ by
    dsimp only [Z₁]
    rw [zonalPoly_one_eq_psum, MvPolynomial.psum, map_sum, Fin.sum_univ_two]
    simp
  have hexp_l : orthHaarExpectation 2
      (fun Q ↦ Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ)) = 5 / 2 := by
    rw [hexp l]; simp [l]; norm_num
  have hvd : vandermondeDiff 2 (![3, 0] : Fin 2 → ℝ) /
      vandermondeDiff 2 (![1, 0] : Fin 2 → ℝ) = 3 := by
    simp only [vandermondeDiff_succ, Fin.prod_univ_one]
    norm_num
  refine ⟨?_, hexp_l, ?_, fun hall ↦ ?_⟩
  · rw [hexp_l, haeval β, haeval l, haeval (fun _ ↦ 1)]
    simp [β, l]; norm_num
  · rw [hvd, haeval β, haeval l]
    simp [β, l]; norm_num
  · have h1 := hall l (fun i ↦ by fin_cases i <;> norm_num [l])
    have h2 := hall ![1, 1] (fun i ↦ by fin_cases i <;> norm_num)
    rw [hexp_l, haeval β, haeval l] at h1
    rw [hexp ![1, 1], haeval β, haeval ![1, 1]] at h2
    simp only [β, l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
    linarith

private lemma msymm_partDeg2_zero (n : ℕ) :
    MvPolynomial.msymm (Fin n) ℝ (partDeg2 0) = MvPolynomial.psum (Fin n) ℝ 2 := by
  ext d
  rw [MvPolynomial.psum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = 2
  · rw [TauCeti.coeff_msymm (σ := Fin n) ℝ (partDeg2 0) hd]
    by_cases hw : TauCeti.weightPartition d hd = partDeg2 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      have hcard1 : (TauCeti.weightPartition d hd).parts.card = 1 := by
        rw [hw]
        change (Multiset.filter (· ≠ 0) ([2] : Multiset ℕ)).card = 1
        decide
      have hsupp1 : d.support.card = 1 := by
        simpa [TauCeti.weightPartition_parts] using hcard1
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hsupp1
      have hsum2 : ∑ i ∈ d.support, d i = 2 := hd
      rw [hi₀, Finset.sum_singleton] at hsum2
      have hd_eq : Finsupp.single i₀ 2 = d := by
        ext i; by_cases hi : i = i₀
        · subst i; simp [hsum2]
        · have hnot : i ∉ d.support := by rw [hi₀]; simp [hi]
          simp [Ne.symm hi, Finsupp.notMem_support_iff.mp hnot]
      rw [Finset.sum_eq_single i₀]
      · simp [hd_eq]
      · intro r _ hne
        refine ite_eq_right_iff.mpr fun h ↦
          absurd ((Finsupp.single_left_inj (by omega)).mp (h.trans hd_eq.symm)) hne
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      refine (Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ?_ hw).symm
      subst h
      refine Nat.Partition.ext ?_
      rw [TauCeti.weightPartition_parts, Finsupp.support_single _ (by omega)]
      change Multiset.map (Finsupp.single i 2) ({i} : Finset (Fin n)).val =
        Multiset.filter (· ≠ 0) ([2] : Multiset ℕ)
      simp
  · rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne (σ := Fin n) ℝ (partDeg2 0) hd]
    exact (Finset.sum_eq_zero fun i _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (by simp [← h]) hd).symm

private lemma psum_one_sq_eq_msymm_deg2 (n : ℕ) :
    (MvPolynomial.psum (Fin n) ℝ 1) ^ 2 =
      MvPolynomial.msymm (Fin n) ℝ (partDeg2 0) +
        (2 : ℝ) • MvPolynomial.msymm (Fin n) ℝ (partDeg2 1) := by
  rw [msymm_partDeg2_zero]
  have hXX : ∀ a b : Fin n,
      (MvPolynomial.X a : MvPolynomial (Fin n) ℝ) * MvPolynomial.X b =
        MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 :=
    fun a b ↦ by rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  ext d
  rw [sq, MvPolynomial.psum, MvPolynomial.psum, Finset.sum_mul]
  change (∑ i : Fin n, (MvPolynomial.X i ^ 1) * ∑ j : Fin n, MvPolynomial.X j ^ 1).coeff d =
    (∑ i : Fin n, MvPolynomial.X i ^ 2).coeff d +
      ((2 : ℝ) • MvPolynomial.msymm (Fin n) ℝ (partDeg2 1)).coeff d
  simp only [pow_one, Finset.mul_sum, hXX, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = 2
  · by_cases hw : TauCeti.weightPartition d hd = partDeg2 1
    · rw [TauCeti.coeff_msymm (σ := Fin n) ℝ (partDeg2 1) hd,
        ite_eq_left_iff.mpr fun h ↦ absurd hw h, mul_one]
      have hcard2 : d.support.card = 2 := by
        have hc : (TauCeti.weightPartition d hd).parts.card = 2 := by
          rw [hw]
          change (Multiset.filter (· ≠ 0) ([1, 1] : Multiset ℕ)).card = 2
          decide
        simpa [TauCeti.weightPartition_parts] using hc
      obtain ⟨i, j, hij, hsupp⟩ := Finset.card_eq_two.mp hcard2
      have hsum2 : ∑ r ∈ d.support, d r = 2 := hd
      rw [hsupp, Finset.sum_pair hij] at hsum2
      have hdi_pos : 1 ≤ d i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp (hsupp ▸ by simp)))
      have hdj_pos : 1 ≤ d j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp (hsupp ▸ by simp)))
      have hdi1 : d i = 1 := by omega
      have hdj1 : d j = 1 := by omega
      have hd_eq : Finsupp.single i 1 + Finsupp.single j 1 = d := by
        ext r; by_cases hri : r = i
        · subst r; simp [hij, hdi1]
        · by_cases hrj : r = j
          · subst r; simp [Ne.symm hij, hdj1]
          · have hnot : r ∉ d.support := by rw [hsupp]; simp [hri, hrj]
            simp [Ne.symm hri, Ne.symm hrj, Finsupp.notMem_support_iff.mp hnot]
      have h0_single : (∑ r : Fin n, if Finsupp.single r 2 = d then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by
          have hc := congrArg (fun f : Fin n →₀ ℕ ↦ f.support.card) h
          rw [Finsupp.support_single _ (by omega), hcard2] at hc
          simp at hc
      rw [h0_single, zero_add]
      have hpair : ∀ a b : Fin n,
          (Finsupp.single a 1 + Finsupp.single b 1 = d) ↔
            (a = i ∧ b = j) ∨ (a = j ∧ b = i) := fun a b ↦ by
        refine ⟨fun h ↦ ?_, ?_⟩
        · have ha_mem : a ∈ d.support := by
            rw [← h, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
          have hb_mem : b ∈ d.support := by
            rw [← h, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
          have hab_ne : a ≠ b := by
            rintro rfl
            have hc := congrArg (fun f : Fin n →₀ ℕ ↦ f.support.card) h
            have h1 : (Finsupp.single a 1 + Finsupp.single a 1).support.card ≤ 1 :=
              (Finset.card_le_card Finsupp.support_add).trans (by
                rw [Finsupp.support_single _ (by omega)]; simp)
            omega
          rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
          · exact absurd rfl hab_ne
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hab_ne
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hd_eq
          · rw [add_comm]; exact hd_eq
      have hsum_ij : (∑ a : Fin n, ∑ b : Fin n,
          if Finsupp.single a 1 + Finsupp.single b 1 = d then (1 : ℝ) else 0) = 2 := by
        rw [Finset.sum_eq_add i j hij]
        · have hi_term : (∑ b : Fin n,
              if Finsupp.single i 1 + Finsupp.single b 1 = d then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single j]
            · simp [hd_eq]
            · intro b _ hbj
              exact ite_eq_right_iff.mpr fun h ↦ by
                rcases (hpair i b).mp h with ⟨_, rfl⟩ | ⟨hji, _⟩
                · exact absurd rfl hbj
                · exact absurd hji hij
            · intro hm; exact absurd (Finset.mem_univ j) hm
          have hj_term : (∑ b : Fin n,
              if Finsupp.single j 1 + Finsupp.single b 1 = d then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single i]
            · simp [add_comm, hd_eq]
            · intro b _ hbi
              exact ite_eq_right_iff.mpr fun h ↦ by
                rcases (hpair j b).mp h with ⟨hij', _⟩ | ⟨_, rfl⟩
                · exact absurd hij'.symm hij
                · exact absurd rfl hbi
            · intro hm; exact absurd (Finset.mem_univ i) hm
          rw [hi_term, hj_term]; norm_num
        · rintro a _ ⟨hai, haj⟩
          exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by
            rcases (hpair a b).mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact absurd rfl hai
            · exact absurd rfl haj
        · intro hm; exact absurd (Finset.mem_univ i) hm
        · intro hm; exact absurd (Finset.mem_univ j) hm
      exact hsum_ij
    · rw [TauCeti.coeff_msymm (σ := Fin n) ℝ (partDeg2 1) hd,
        ite_eq_right_iff.mpr fun h ↦ absurd h hw, mul_zero, add_zero]
      have hcard_ne2 : d.support.card ≠ 2 := fun hc2 ↦ hw (by
        refine Nat.Partition.ext ?_
        have hsum2 : ∑ r ∈ d.support, d r = 2 := hd
        obtain ⟨i, j, hij, hsupp⟩ := Finset.card_eq_two.mp hc2
        rw [hsupp, Finset.sum_pair hij] at hsum2
        have hdi1 : d i = 1 := by
          have := Nat.pos_of_ne_zero
            (Finsupp.mem_support_iff.mp (hsupp ▸ by simp : i ∈ d.support))
          have := Nat.pos_of_ne_zero
            (Finsupp.mem_support_iff.mp (hsupp ▸ by simp : j ∈ d.support))
          omega
        have hdj1 : d j = 1 := by omega
        rw [TauCeti.weightPartition_parts, hsupp]
        change Multiset.map d ({i, j} : Finset (Fin n)).val =
          Multiset.filter (· ≠ 0) ([1, 1] : Multiset ℕ)
        rw [Finset.insert_val_of_notMem (by simp [hij])]
        simp [hdi1, hdj1]; rfl)
      have hcard1 : d.support.card = 1 := by
        have hpos_sum : ∑ r ∈ d.support, d r = 2 := hd
        rcases Nat.lt_trichotomy d.support.card 1 with hlt | heq | hgt
        · have hemp : d.support = ∅ := Finset.card_eq_zero.mp (by omega)
          simp [hemp] at hpos_sum
        · exact heq
        · have hge3 : 3 ≤ d.support.card := by omega
          have hsum3 : 3 ≤ ∑ r ∈ d.support, d r :=
            calc 3 ≤ ∑ _ ∈ d.support, 1 := by simp; omega
              _ ≤ ∑ r ∈ d.support, d r := Finset.sum_le_sum fun r hr ↦
                  Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr))
          omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
      have hsum2 : ∑ r ∈ d.support, d r = 2 := hd
      rw [hi₀, Finset.sum_singleton] at hsum2
      have hd_eq : Finsupp.single i₀ 2 = d := by
        ext r; by_cases hr : r = i₀
        · subst r; simp [hsum2]
        · have hnot : r ∉ d.support := by rw [hi₀]; simp [hr]
          simp [Ne.symm hr, Finsupp.notMem_support_iff.mp hnot]
      have hsum_single : (∑ r : Fin n, if Finsupp.single r 2 = d then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [hd_eq]
        · intro r _ hne
          refine ite_eq_right_iff.mpr fun h ↦
            absurd ((Finsupp.single_left_inj (by omega)).mp (h.trans hd_eq.symm)) hne
        · intro hm; exact absurd (Finset.mem_univ i₀) hm
      have hsum_pair : (∑ a : Fin n, ∑ b : Fin n,
          if Finsupp.single a 1 + Finsupp.single b 1 = d then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single i₀]
          · have h2 : Finsupp.single i₀ 1 + Finsupp.single i₀ 1 = Finsupp.single i₀ 2 :=
              (Finsupp.single_add i₀ 1 1).symm
            simp [h2, hd_eq]
          · intro b _ hbi
            exact ite_eq_right_iff.mpr fun h ↦ by
              have hb_mem : b ∈ d.support := by
                rw [← h, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
                omega
              rw [hi₀, Finset.mem_singleton] at hb_mem
              exact absurd hb_mem hbi
          · intro hm; exact absurd (Finset.mem_univ i₀) hm
        · intro a _ hai
          exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by
            have ha_mem : a ∈ d.support := by
              rw [← h, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
              omega
            rw [hi₀, Finset.mem_singleton] at ha_mem
            exact absurd ha_mem hai
        · intro hm; exact absurd (Finset.mem_univ i₀) hm
      rw [hsum_pair, hsum_single]
  · rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne (σ := Fin n) ℝ (partDeg2 1) hd,
      mul_zero, add_zero]
    have h0_single : (∑ r : Fin n, if Finsupp.single r 2 = d then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by simp [← h]) hd
    have h0_pair : (∑ a : Fin n, ∑ b : Fin n,
        if Finsupp.single a 1 + Finsupp.single b 1 = d then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (by
          rw [← h, map_add, Finsupp.degree_single, Finsupp.degree_single]) hd
    rw [h0_pair, h0_single]

/-- Agreement between the recursive zonal polynomial `zonalPoly n 2` and `zonalTablePoly2 n`. -/
theorem zonalPoly_eq_zonalTablePoly2 (n : ℕ) (i : Fin 2) :
    zonalPoly n 2 (partDeg2 i) = zonalTablePoly2 n i := by
  have hsort2_0 : (partDeg2 0).parts.sort (· ≥ ·) = [2] := by
    dsimp only [partDeg2]
    exact sort_parts_mkPartition 2 [2] _ (by decide) (by decide)
  have hsort2_1 : (partDeg2 1).parts.sort (· ≥ ·) = [1, 1] := by
    dsimp only [partDeg2]
    exact sort_parts_mkPartition 2 [1, 1] _ (by decide) (by decide)
  have hbot : bottomPartition 2 = partDeg2 1 := by
    refine Nat.Partition.ext ?_
    rw [bottomPartition_parts]
    change Multiset.replicate 2 1 = Multiset.filter (· ≠ 0) ([1, 1] : Multiset ℕ)
    decide
  have htop_part : ∀ g : (2 : ℕ).Partition, g = partDeg2 0 ∨ g = partDeg2 1 := by
    intro g
    have hlen : (g.parts.sort (· ≥ ·)).length ≤ 2 := by
      rw [Multiset.length_sort]; exact g.card_parts_le
    have hsort_sum : (g.parts.sort (· ≥ ·)).sum = 2 := by rw [Nat.Partition.sum_sort_parts]
    have hsort_pos : ∀ x ∈ g.parts.sort (· ≥ ·), 1 ≤ x := fun x hx ↦
      g.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
    cases hs : g.parts.sort (· ≥ ·) with
    | nil => simp [hs] at hsort_sum
    | cons a L =>
      cases L with
      | nil =>
        rw [hs, List.sum_cons, List.sum_nil, add_zero] at hsort_sum
        subst a
        left
        refine Nat.Partition.sort_parts_injective ?_
        change g.parts.sort (· ≥ ·) = (partDeg2 0).parts.sort (· ≥ ·)
        rw [hs, hsort2_0]
      | cons b L' =>
        cases L' with
        | nil =>
          rw [hs, List.sum_cons, List.sum_cons, List.sum_nil, add_zero] at hsort_sum
          have ha := hsort_pos a (by simp [hs])
          have hb := hsort_pos b (by simp [hs])
          have ha1 : a = 1 := by omega
          have hb1 : b = 1 := by omega
          subst ha1 hb1
          right
          refine Nat.Partition.sort_parts_injective ?_
          change g.parts.sort (· ≥ ·) = (partDeg2 1).parts.sort (· ≥ ·)
          rw [hs, hsort2_1]
        | cons c L'' => simp [hs] at hlen
  have h01_ne : partDeg2 0 ≠ partDeg2 1 := by
    intro h
    have h1 := congrArg (fun p : (2 : ℕ).Partition ↦ p.parts.card) h
    change (Multiset.filter (· ≠ 0) ([2] : Multiset ℕ)).card =
      (Multiset.filter (· ≠ 0) ([1, 1] : Multiset ℕ)).card at h1
    revert h1; decide
  have hsum_deg2 : ∀ m : ℕ, zonalPoly m 2 (partDeg2 0) =
      jamesZonalCoeff (partDeg2 0) (partDeg2 0) • MvPolynomial.msymm (Fin m) ℝ (partDeg2 0) +
        (2 : ℝ) • MvPolynomial.msymm (Fin m) ℝ (partDeg2 1) := fun m ↦ by
    rw [zonalPoly_def]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (partDeg2 0)),
      ← Finset.add_sum_erase (Finset.univ.erase (partDeg2 0)) _
        (Finset.mem_erase.mpr ⟨h01_ne.symm, Finset.mem_univ (partDeg2 1)⟩),
      Finset.sum_eq_zero (fun g hg ↦ by
        rcases htop_part g with rfl | rfl
        · exact absurd rfl (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).1
        · exact absurd rfl (Finset.mem_erase.mp hg).1),
      add_zero, ← hbot, jamesZonalCoeff_bottom]
    norm_num
  have hmsymm1_eq : MvPolynomial.msymm (Fin 2) ℝ (partDeg2 1) =
      ((2 : ℝ)⁻¹) • ((MvPolynomial.psum (Fin 2) ℝ 1) ^ 2 -
        MvPolynomial.msymm (Fin 2) ℝ (partDeg2 0)) := by
    rw [psum_one_sq_eq_msymm_deg2, add_sub_cancel_left, smul_smul]
    norm_num
  have hcoeff00 : jamesZonalCoeff (partDeg2 0) (partDeg2 0) = 3 := by
    let y2 : Fin 2 → ℝ := ![1, 2]
    have hy2_inj : Function.Injective y2 := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [y2]
    have hlb := laplaceBeltramiRadial_zonalPoly (partDeg2 0) hy2_inj
    rw [hsum_deg2 2] at hlb
    have hm0_val : MvPolynomial.aeval y2 (MvPolynomial.msymm (Fin 2) ℝ (partDeg2 0)) = 5 := by
      rw [msymm_partDeg2_zero, MvPolynomial.psum, map_sum, Fin.sum_univ_two]
      simp [y2]; norm_num
    have hm1_val : MvPolynomial.aeval y2 (MvPolynomial.msymm (Fin 2) ℝ (partDeg2 1)) = 2 := by
      rw [hmsymm1_eq, map_smul, map_sub, hm0_val, map_pow, MvPolynomial.psum, map_sum,
        Fin.sum_univ_two]
      simp [y2]; norm_num
    have heig2 : laplaceBeltramiRadialEigenvalue 2 (padParts 2 (partDeg2 0)) = 6 := by
      rw [laplaceBeltramiRadialEigenvalue_def]
      simp_rw [padParts_apply]
      rw [hsort2_0, Fin.sum_univ_two]
      norm_num
    have hlb_lhs :
        laplaceBeltramiRadial 2
          (fun z ↦ MvPolynomial.aeval z
            (jamesZonalCoeff (partDeg2 0) (partDeg2 0) •
                MvPolynomial.msymm (Fin 2) ℝ (partDeg2 0) +
              (2 : ℝ) • MvPolynomial.msymm (Fin 2) ℝ (partDeg2 1))) y2 =
        jamesZonalCoeff (partDeg2 0) (partDeg2 0) * 34 + 2 * 6 := by
      have hpoly2 :
          (fun z : Fin 2 → ℝ ↦ MvPolynomial.aeval z
            (jamesZonalCoeff (partDeg2 0) (partDeg2 0) •
                MvPolynomial.msymm (Fin 2) ℝ (partDeg2 0) +
              (2 : ℝ) • MvPolynomial.msymm (Fin 2) ℝ (partDeg2 1))) =
          fun z : Fin 2 → ℝ ↦
            jamesZonalCoeff (partDeg2 0) (partDeg2 0) * (z 0 ^ 2 + z 1 ^ 2) +
              2 * (z 0 * z 1) := by
        ext z
        have hm0z : MvPolynomial.aeval z (MvPolynomial.msymm (Fin 2) ℝ (partDeg2 0)) =
            z 0 ^ 2 + z 1 ^ 2 := by
          rw [msymm_partDeg2_zero, MvPolynomial.psum, map_sum, Fin.sum_univ_two]; simp
        have hm1z : MvPolynomial.aeval z (MvPolynomial.msymm (Fin 2) ℝ (partDeg2 1)) =
            z 0 * z 1 := by
          rw [hmsymm1_eq, map_smul, map_sub, hm0z, map_pow, MvPolynomial.psum, map_sum,
            Fin.sum_univ_two]
          simp; ring
        rw [map_add, map_smul, map_smul, hm0z, hm1z, smul_eq_mul, smul_eq_mul]
      rw [hpoly2, laplaceBeltramiRadial_def]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      rw [herase0, herase1, Finset.sum_singleton, Finset.sum_singleton]
      have hderiv_quad : ∀ (a b t : ℝ),
          HasDerivAt
            (fun s : ℝ ↦ jamesZonalCoeff (partDeg2 0) (partDeg2 0) * (s ^ 2 + a) + 2 * (s * b))
            (jamesZonalCoeff (partDeg2 0) (partDeg2 0) * (2 * t) + 2 * b) t :=
        fun a b t ↦ by
          have h := (((hasDerivAt_pow 2 t).add_const a).const_mul
            (jamesZonalCoeff (partDeg2 0) (partDeg2 0))).add
            (((hasDerivAt_id t).mul_const b).const_mul 2)
          refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
          · simp only [Pi.add_apply, id_eq]
          · ring
      have hderiv2_quad : ∀ (a b t : ℝ),
          iteratedDeriv 2
            (fun s : ℝ ↦ jamesZonalCoeff (partDeg2 0) (partDeg2 0) * (s ^ 2 + a) + 2 * (s * b)) t =
            jamesZonalCoeff (partDeg2 0) (partDeg2 0) * 2 :=
        fun a b t ↦ by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          have hf' : (deriv fun s : ℝ ↦
              jamesZonalCoeff (partDeg2 0) (partDeg2 0) * (s ^ 2 + a) + 2 * (s * b)) =
              fun s : ℝ ↦ jamesZonalCoeff (partDeg2 0) (partDeg2 0) * (2 * s) + 2 * b := by
            ext s; exact (hderiv_quad a b s).deriv
          rw [hf']
          have h2 := (((hasDerivAt_id t).const_mul 2).const_mul
            (jamesZonalCoeff (partDeg2 0) (partDeg2 0))).add_const (2 * b)
          exact ((h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
            simp only [id_eq])).congr_deriv (by ring)).deriv
      have hu0 : (fun t : ℝ ↦ jamesZonalCoeff (partDeg2 0) (partDeg2 0) *
          (Function.update y2 0 t 0 ^ 2 + Function.update y2 0 t 1 ^ 2) +
          2 * (Function.update y2 0 t 0 * Function.update y2 0 t 1)) =
          fun t : ℝ ↦ jamesZonalCoeff (partDeg2 0) (partDeg2 0) * (t ^ 2 + y2 1 ^ 2) +
            2 * (t * y2 1) := by ext t; simp
      have hu1 : (fun t : ℝ ↦ jamesZonalCoeff (partDeg2 0) (partDeg2 0) *
          (Function.update y2 1 t 0 ^ 2 + Function.update y2 1 t 1 ^ 2) +
          2 * (Function.update y2 1 t 0 * Function.update y2 1 t 1)) =
          fun t : ℝ ↦ jamesZonalCoeff (partDeg2 0) (partDeg2 0) * (t ^ 2 + y2 0 ^ 2) +
            2 * (t * y2 0) := by ext t; simp; ring
      rw [hu0, hu1, (hderiv_quad (y2 1 ^ 2) (y2 1) (y2 0)).deriv,
        (hderiv_quad (y2 0 ^ 2) (y2 0) (y2 1)).deriv,
        hderiv2_quad (y2 1 ^ 2) (y2 1) (y2 0), hderiv2_quad (y2 0 ^ 2) (y2 0) (y2 1)]
      simp [y2]; norm_num; ring
    rw [hlb_lhs, map_add, map_smul, map_smul, hm0_val, hm1_val, heig2] at hlb
    simp only [smul_eq_mul] at hlb
    linarith
  have hndom : ¬ (partDeg2 1).Dominates (partDeg2 0) := by
    rw [Nat.Partition.dominates_iff, hsort2_1, hsort2_0]
    intro h
    have h1 := h 1
    simp at h1
  fin_cases i
  · change zonalPoly n 2 (partDeg2 0) = zonalTablePoly2 n 0
    rw [hsum_deg2 n, hcoeff00]
    dsimp only [zonalTablePoly2]
    rw [psum_one_sq_eq_msymm_deg2, msymm_partDeg2_zero]
    norm_num [Algebra.smul_def]
    simp only [map_ofNat]
    ring
  · change zonalPoly n 2 (partDeg2 1) = zonalTablePoly2 n 1
    rw [zonalPoly_def]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (partDeg2 0)),
      ← Finset.add_sum_erase (Finset.univ.erase (partDeg2 0)) _
        (Finset.mem_erase.mpr ⟨h01_ne.symm, Finset.mem_univ (partDeg2 1)⟩),
      Finset.sum_eq_zero (fun g hg ↦ by
        rcases htop_part g with rfl | rfl
        · exact absurd rfl (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).1
        · exact absurd rfl (Finset.mem_erase.mp hg).1),
      add_zero, jamesZonalCoeff_eq_zero_of_not_dominates hndom, zero_smul, zero_add,
      ← hbot, jamesZonalCoeff_bottom]
    dsimp only [zonalTablePoly2]
    rw [psum_one_sq_eq_msymm_deg2, msymm_partDeg2_zero, add_sub_cancel_left]
    norm_num; rw [hbot]

/-- For partition `(2^2 1)`, omitting the leading `s₁⁵` term from `zonalTablePoly5 1 4` yields `-1`
instead of `0` at `x = (1) ∈ ℝ¹`. -/
theorem erratum_table1_line719_2_2_1 :
    let s₁ := MvPolynomial.psum (Fin 1) ℝ 1
    let s₂ := MvPolynomial.psum (Fin 1) ℝ 2
    let s₃ := MvPolynomial.psum (Fin 1) ℝ 3
    let s₄ := MvPolynomial.psum (Fin 1) ℝ 4
    let s₅ := MvPolynomial.psum (Fin 1) ℝ 5
    let printed := 5 * s₁ * s₂ ^ 2 - 10 * s₁ ^ 2 * s₃ - 10 * s₂ * s₃ + 10 * s₁ * s₄ + 4 * s₅
    MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) printed ≠
      MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) (zonalTablePoly5 1 4) := by
  simp [zonalTablePoly5, MvPolynomial.psum]

/-- For partition `(2 1^3)`, the garbled expression `s₁⁵ - 40 s₁² s₁² s₃² + 10 s₂ s₃ + 6 s₁ s₄ -
12 s₅` evaluates to `-35` instead of `0` at `x = (1) ∈ ℝ¹`. -/
theorem erratum_table1_line720_2_1_1_1 :
    let s₁ := MvPolynomial.psum (Fin 1) ℝ 1
    let s₂ := MvPolynomial.psum (Fin 1) ℝ 2
    let s₃ := MvPolynomial.psum (Fin 1) ℝ 3
    let s₄ := MvPolynomial.psum (Fin 1) ℝ 4
    let s₅ := MvPolynomial.psum (Fin 1) ℝ 5
    let printed := s₁ ^ 5 - 40 * s₁ ^ 2 * s₁ ^ 2 * s₃ ^ 2 + 10 * s₂ * s₃ + 6 * s₁ * s₄ - 12 * s₅
    MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) printed ≠
      MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) (zonalTablePoly5 1 5) := by
  simp [zonalTablePoly5, MvPolynomial.psum]; norm_num

/-- For partition `(1^5)`, the truncated expression `s₁⁵ - 10 s₁³ s₂ + 15 s₁ s₂² + 20 s₁² - 2`
evaluates to `24` instead of `0` at `x = (1) ∈ ℝ¹`. -/
theorem erratum_table1_line722_1_5 :
    let s₁ := MvPolynomial.psum (Fin 1) ℝ 1
    let s₂ := MvPolynomial.psum (Fin 1) ℝ 2
    let printed := s₁ ^ 5 - 10 * s₁ ^ 3 * s₂ + 15 * s₁ * s₂ ^ 2 + 20 * s₁ ^ 2 - 2
    MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) printed ≠
      MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℝ)) (zonalTablePoly5 1 6) := by
  simp [zonalTablePoly5, MvPolynomial.psum]; norm_num

end AppendixTable

end Papers.arxiv_2410_13558
