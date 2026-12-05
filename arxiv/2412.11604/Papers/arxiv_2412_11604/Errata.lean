module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "The Hecke-Baxter operators via Heisenberg group extensions", arXiv:2412.11604,
   https://arxiv.org/abs/2412.11604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11604.HeckeBaxter
public import Papers.arxiv_2412_11604.MatrixElement
public import Papers.arxiv_2412_11604.SymplecticFactorization
public import Papers.arxiv_2412_11604.SymplecticSchwartz
public import Papers.arxiv_2412_11604.SymplecticSpherical
public import Papers.arxiv_2412_11604.UEAFactorization

/-!
# Counterexamples and Structural Disproofs for `arXiv:2412.11604v1`

This module provides compiling, genuine-carrier counterexamples and structural disproofs (proved
under standard Lean axioms) for every confirmed discrepancy in
`main.tex` (`arXiv:2412.11604v1`), paired with non-vacuity witnesses
for the repaired objects:

1. **Section 3 (`main.tex:885`)** — sign error in the rank-one decoupling generator
   `H̃ = H - (1/2) C⁻¹ (X Y + Y X)`: `gl1_oscillator_sign_counterexample_uea`,
   `gl1_oscillator_sign_counterexample`.
2. **Section 4 (`main.tex:1232–1233, 1243`)** — inverted matrix argument `g₁ g₂⁻¹` and omitted
   unitary Jacobian `|det(g₁⁻¹ g₂)|^{(ℓ+1)/2}` in the generalized matrix element `W_{γ,c}`:
   `matrixElement_exponent_inversion_counterexample`,
   `matrixElement_missing_jacobian_counterexample`.
3. **Section 4 (`main.tex:1265`, Theorem 4.2 `\label{UBO12}`)** — exponent typo `s + s/2` instead
   of `s + ℓ/2`: `theorem_ubo12_exponent_typo_counterexample`.
4. **Section 5 (`main.tex:1361–1390`)** — Jacobi obstruction proving non-existence of the
   two-sided semidirect sum `(𝔰𝔭_{2ℓ+2} ⊕ 𝔰𝔭_{2ℓ+2}) ⋊ ℋ^{(ℓ+1)}`:
   `hsp_two_sided_jacobi_obstruction_aL_bR`, `hsp_two_sided_jacobi_obstruction_bL_bR`,
   `hsp_two_sided_no_lie_algebra`, plus non-vacuity of the repaired extensions
   `hsp_repaired_extensions_nonempty`.
5. **Section 5 (`main.tex:1448–1460`, Lemma 5.1 `\label{LEM1}`)** — omitted Weyl-ordering shift
   `±(ℓ+1)/2 δ_{ij}` in `â^{L,R}_{ij}` and flipped signs in `b̂^R_{ij}, ĉ^R_{ij}`:
   `sp_oscillator_unsymmetrized_commutator_identity`,
   `sp_oscillator_unsymmetrized_commutator_counterexample`,
   `sp_right_oscillator_sign_counterexample`.
6. **Section 5 (`main.tex:1489–1497`)** — sign errors in the right symplectic differential
   operators `b^R_{ij}, c^R_{ij}`: `sp_right_schwartz_sign_counterexample`.
7. **Section 5 (`main.tex:1582–1607`, Definition `SPsphvec`)** — diagonal metaplectic zero-point
   shift `(b^L_{ii} - c^L_{ii}) φ = -(i n) φ ≠ 0`:
   `sp_spherical_gaussian_metaplectic_shift`, `sp_spherical_gaussian_right_metaplectic_shift`.
8. **Section 5 (`main.tex:1610–1636`, Definition `SPwhitvec`)** — algebraic inconsistency and
   analytic failure on `δ_I` of `(b^L_{ij} - c^R_{ij}) ψ = 0`:
   `sp_whittaker_algebraic_inconsistency`, `sp_whittaker_delta_counterexample`,
   `sp_whittaker_delta_counterexample_corrected`.

See `Papers/arxiv_2412_11604/README.md` (`## Formalization Notes`) for full prose documentation
and repair references.
-/

public section

namespace Papers.arxiv_2412_11604

open Complex Matrix OreLocalization Algebra.TensorProduct
open scoped Matrix.Norms.Elementwise SchwartzMap TensorProduct

/-! ### 1. Section 3 (`main.tex:885`): sign error in rank-one `H̃` -/

section Erratum1_GL1Sign

/-- In `LocalizedHgl1UEA K` (`2` invertible), the literal decoupling formula
`H_lit = H - (1/2) C⁻¹ (X Y + Y X)` from `main.tex:885` satisfies `[H_lit, X] = 2 X` rather than
`0` (compare the repaired `hgl1HTilde` in `UEAFactorization.lean`). -/
theorem gl1_oscillator_sign_counterexample_uea {K : Type*} [CommRing K] [Invertible (2 : K)] :
    let H_lit : LocalizedHgl1UEA K :=
      locHgl1H K -
        (⅟(2 : K)) • (hgl1CInv K * (locHgl1X K * locHgl1Y K + locHgl1Y K * locHgl1X K))
    H_lit * locHgl1X K - locHgl1X K * H_lit = (2 : K) • locHgl1X K := by
  intro H_lit
  have hHX : locHgl1H K * locHgl1X K - locHgl1X K * locHgl1H K = locHgl1X K := by
    rw [locHgl1H_def, locHgl1X_def, localizedUEAIota_comm, hgl1_lie_H_X]
  have hsum : H_lit + hgl1HTilde (K := K) = (2 : K) • locHgl1H K := by
    rw [hgl1HTilde_def]
    simp only [H_lit, two_smul]
    abel
  have hcomm_sum : (H_lit + hgl1HTilde (K := K)) * locHgl1X K -
      locHgl1X K * (H_lit + hgl1HTilde (K := K)) = (2 : K) • locHgl1X K := by
    rw [hsum, smul_mul_assoc, mul_smul_comm, ← smul_sub, hHX]
  have htilde : hgl1HTilde (K := K) * locHgl1X K - locHgl1X K * hgl1HTilde (K := K) = 0 :=
    hgl1HTilde_comm_X
  calc
    H_lit * locHgl1X K - locHgl1X K * H_lit
        = ((H_lit + hgl1HTilde (K := K)) * locHgl1X K -
            locHgl1X K * (H_lit + hgl1HTilde (K := K))) -
          (hgl1HTilde (K := K) * locHgl1X K - locHgl1X K * hgl1HTilde (K := K)) := by
            simp only [add_mul, mul_add]; abel
    _ = (2 : K) • locHgl1X K := by rw [hcomm_sum, htilde, sub_zero]

/-- On the paper's rank-one Schwartz realization `𝓢(ℝ, ℂ)` (`main.tex:899–901`), the literal
operator `H_lit = H - (1/2) (i c)⁻¹ (X Y + Y X)` from `main.tex:885` does NOT commute with `X`
for any `κ : ℝ` and `c > 0`. -/
theorem gl1_oscillator_sign_counterexample (κ c : ℝ) (hc : 0 < c) :
    let H_lit : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
      schwartzH1 κ -
        ((1 / 2 : ℂ) * (Complex.I * (c : ℂ))⁻¹) •
          (schwartzX1.comp (schwartzY1 c) + (schwartzY1 c).comp schwartzX1)
    H_lit.comp schwartzX1 - schwartzX1.comp H_lit ≠ 0 := by
  intro H_lit hzero
  have hsum : H_lit + schwartzH1Tilde κ c = (2 : ℂ) • schwartzH1 κ := by
    rw [schwartzH1Tilde_def]
    simp only [H_lit, two_smul]
    abel
  have hcomm : H_lit.comp schwartzX1 - schwartzX1.comp H_lit = (2 : ℂ) • schwartzX1 := by
    have htilde := schwartz_comm_H1Tilde_X1 κ hc.ne'
    have hHX := schwartz_comm_H1_X1 κ
    have h2 : (H_lit + schwartzH1Tilde κ c).comp schwartzX1 -
        schwartzX1.comp (H_lit + schwartzH1Tilde κ c) = (2 : ℂ) • schwartzX1 := by
      rw [hsum, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ← smul_sub, hHX]
    calc
      H_lit.comp schwartzX1 - schwartzX1.comp H_lit
          = ((H_lit + schwartzH1Tilde κ c).comp schwartzX1 -
              schwartzX1.comp (H_lit + schwartzH1Tilde κ c)) -
            ((schwartzH1Tilde κ c).comp schwartzX1 -
              schwartzX1.comp (schwartzH1Tilde κ c)) := by
              simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]; abel
      _ = (2 : ℂ) • schwartzX1 := by rw [h2, htilde, sub_zero]
  have h2X : ((2 : ℂ) • schwartzX1) (gl1SphericalVec c hc) 1 = 0 := by
    rw [← hcomm, hzero]
    rfl
  change (2 : ℂ) * schwartzX1 (gl1SphericalVec c hc) 1 = 0 at h2X
  rw [schwartzX1_apply, gl1SphericalVec_apply] at h2X
  simp [Complex.I_ne_zero, Complex.exp_ne_zero] at h2X

end Erratum1_GL1Sign

/-! ### 2. Section 4 (`main.tex:1232–1233, 1243`): matrix element exponent and Jacobian -/

section Erratum2_MatrixElement

/-- The `1 × 1` matrix `2 · I` as an element of `GL (Fin 1) ℝ`. -/
noncomputable def gl1Two : GL (Fin 1) ℝ :=
  glOneMulEquivUnits.symm (Units.mk0 (2 : ℝ) (by norm_num))

@[simp]
theorem gl1Two_val : (gl1Two : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of (fun _ _ ↦ (2 : ℝ)) := by
  ext i j
  fin_cases i; fin_cases j
  change gl1Two.val 0 0 = 2
  rw [← glOneMulEquivUnits_val gl1Two, gl1Two, MulEquiv.apply_symm_apply]
  rfl

theorem gl1Two_det : (gl1Two : Matrix (Fin 1) (Fin 1) ℝ).det = 2 := by
  rw [gl1Two_val, Matrix.det_fin_one]
  rfl

/-- Counterexample to `main.tex:1233`, which prints `Tr[(g₁ g₂⁻¹)ᵀ (g₁ g₂⁻¹)]` instead of
`Tr[(g₁⁻¹ g₂)ᵀ (g₁⁻¹ g₂)]` obtained from `(1231)` at `x = I`: for `g₁ = 1`, `g₂ = 2 · I`, `c = 1`,
the two Gaussian factors are `e⁻²` and `e⁻¹/⁸` and hence unequal. -/
theorem matrixElement_exponent_inversion_counterexample :
    let g₁ : GL (Fin 1) ℝ := 1
    let g₂ : GL (Fin 1) ℝ := gl1Two
    let c : ℝ := 1
    Complex.exp (-(1 / (2 * (c : ℂ))) * (((g₁⁻¹ * g₂).valᵀ * (g₁⁻¹ * g₂).val).trace : ℂ)) ≠
      Complex.exp (-(1 / (2 * (c : ℂ))) * (((g₁ * g₂⁻¹).valᵀ * (g₁ * g₂⁻¹).val).trace : ℂ)) := by
  intro g₁ g₂ c hEq
  have h1 : (((g₁⁻¹ * g₂).valᵀ * (g₁⁻¹ * g₂).val).trace : ℝ) = 4 := by
    simp only [g₁, g₂, inv_one, one_mul, gl1Two_val, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have h2val : (g₂⁻¹).val 0 0 = 2⁻¹ := by
    have hmul : (g₂.val * (g₂⁻¹).val) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
      congrFun (congrFun (Units.mul_inv g₂) 0) 0
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq] at hmul
    have hg2 : g₂.val 0 0 = 2 := by
      change (gl1Two : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 2
      rw [gl1Two_val]; rfl
    rw [hg2] at hmul
    linarith
  have h2 : (((g₁ * g₂⁻¹).valᵀ * (g₁ * g₂⁻¹).val).trace : ℝ) = 1 / 4 := by
    simp only [g₁, one_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change (g₂⁻¹).val 0 0 * (g₂⁻¹).val 0 0 = 1 / 4
    rw [h2val]
    norm_num
  have hre : Real.exp (-2 : ℝ) = Real.exp (-(1 / 8 : ℝ)) := by
    have hEq' : Complex.exp ((-2 : ℝ) : ℂ) = Complex.exp ((-(1 / 8 : ℝ)) : ℂ) := by
      have hc1 : -(1 / (2 * (c : ℂ))) * (((g₁⁻¹ * g₂).valᵀ * (g₁⁻¹ * g₂).val).trace : ℂ) =
          ((-2 : ℝ) : ℂ) := by
        rw [h1]; push_cast [c]; ring
      have hc2 : -(1 / (2 * (c : ℂ))) * (((g₁ * g₂⁻¹).valᵀ * (g₁ * g₂⁻¹).val).trace : ℂ) =
          ((-(1 / 8 : ℝ)) : ℂ) := by
        rw [h2]; push_cast [c]; ring
      rwa [hc1, hc2] at hEq
    exact Complex.ofReal_injective (by
      simpa only [Complex.ofReal_exp, Complex.ofReal_neg] using hEq')
  have hlin : (-2 : ℝ) = -(1 / 8 : ℝ) := Real.exp_injective hre
  norm_num at hlin

/-- Counterexample to `main.tex:1243`, which writes `W_{γ,c}(g) = Φ_γ(g) exp(-Tr(gᵀ g)/(2c))`
without the unitary Jacobian factor `|det g|^{(ℓ+1)/2}` arising from `(1106)`/`(1110)` and used in
`(1300)`: for `ℓ = 0`, `Φ ≡ 1`, `c = 1`, `g = 2 · I`, the true matrix element is `√2 e⁻² ≠ e⁻²`. -/
theorem matrixElement_missing_jacobian_counterexample :
    hglMatrixElement 0 (fun _ ↦ (1 : ℂ)) 1 one_pos 1 gl1Two ≠
      (1 : ℂ) * Complex.exp (-(1 / (2 * (1 : ℂ))) * ((gl1Two.valᵀ * gl1Two.val).trace : ℂ)) := by
  rw [hglMatrixElement_one_left]
  intro hEq
  have hexp_ne :
      Complex.exp (-(1 / (2 * (1 : ℂ))) * ((gl1Two.valᵀ * gl1Two.val).trace : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hpow : ((|gl1Two.val.det| : ℝ) : ℂ) ^ (((0 + 1 : ℕ) : ℂ) / 2) = 1 := by
    have hmul :
        (1 : ℂ) * ((|gl1Two.val.det| : ℝ) : ℂ) ^ (((0 + 1 : ℕ) : ℂ) / 2) *
          Complex.exp (-(1 / (2 * (1 : ℂ))) * ((gl1Two.valᵀ * gl1Two.val).trace : ℂ)) =
        (1 : ℂ) *
          Complex.exp (-(1 / (2 * (1 : ℂ))) * ((gl1Two.valᵀ * gl1Two.val).trace : ℂ)) := hEq
    have hc := mul_right_cancel₀ hexp_ne hmul
    simpa using hc
  rw [gl1Two_det, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hpow
  have hreal : (2 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    have h1 : (((2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (1 : ℂ) := by
      rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
      simpa using hpow
    exact Complex.ofReal_injective h1
  have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) hreal
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  norm_num at hsq

end Erratum2_MatrixElement

/-! ### 3. Section 4 (`main.tex:1265`, Theorem 4.2 `\label{UBO12}`): `s + s/2` typo -/

section Erratum3_UBO12Typo

/-- Counterexample to the printed exponent `s + s/2` in Theorem 4.2 (`\label{UBO12}`,
`main.tex:1265`) vs. the true definition `(703)` (`s + ℓ/2`) and proof `(1300)`:
for `ℓ = 0`, `κ = 0` (`s = 1/2`), `c = 1`, `g = 2 · I`, `|det g|^{s + s/2} = 2^{3/4} ≠ 2^{1/2}`. -/
theorem theorem_ubo12_exponent_typo_counterexample :
    let s : ℂ := Complex.I * (0 : ℝ) + 1 / 2
    heckeBaxterKernel 0 s 1 gl1Two ≠
      ((|gl1Two.val.det| : ℝ) : ℂ) ^ (s + s / 2) *
        Complex.exp (-(1 / (2 * (1 : ℂ))) * ((gl1Two.valᵀ * gl1Two.val).trace : ℂ)) := by
  intro s hEq
  rw [heckeBaxterKernel_def] at hEq
  have hexp_ne :
      Complex.exp (-(1 / (2 * (1 : ℂ))) * ((gl1Two.valᵀ * gl1Two.val).trace : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hpow := mul_right_cancel₀ hexp_ne hEq
  rw [gl1Two_det, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hpow
  have hs1 : s + ((0 : ℕ) : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) := by simp [s]
  have hs2 : s + s / 2 = ((3 / 4 : ℝ) : ℂ) := by simp only [s]; push_cast; ring
  rw [hs1, hs2, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2),
    ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)] at hpow
  have hreal : (2 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) := Complex.ofReal_injective hpow
  have h4 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 4 = ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := congrArg (· ^ 4) hreal
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h4
  norm_num at h4

end Erratum3_UBO12Typo

/-! ### 4. Section 5 (`main.tex:1361–1390`): Jacobi obstruction for two-sided `𝔥𝔰𝔭_{2ℓ+2}` -/

section Erratum4_TwoSidedHspObstruction

/-- Direct derivation-commutator obstruction: for every `n ≥ 1` and commutative ring `R` with
`(4 : R) ≠ 0`, the left `a^L_{00}` derivation and right `b^R_{00}` derivation on
`MatrixHeisenberg R n` do NOT commute (`[a^L_{00}, b^R_{00}](Y_{00}) = 4 X_{00} ≠ 0`),
disproving the existence of the two-sided semidirect sum `(𝔰𝔭_{2n} ⊕ 𝔰𝔭_{2n}) ⋊ ℋ^{(n)}`
claimed in `main.tex:1361–1390`. -/
theorem hsp_two_sided_jacobi_obstruction_aL_bR {R : Type*} [CommRing R] (h4 : (4 : R) ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    ⁅spLeftDerivation R n (spA ⟨0, hn⟩ ⟨0, hn⟩),
      spRightDerivation R n (spB ⟨0, hn⟩ ⟨0, hn⟩)⁆ ≠ 0 := by
  intro hzero
  let i0 : Fin n := ⟨0, hn⟩
  have hRB_Y : spRightDerivation R n (spB i0 i0) (heisY i0 i0) =
      -(heisX i0 i0 : MatrixHeisenberg R n) - heisX i0 i0 := by
    have h := congrArg (fun z : HspRightLieAlgebra R n ↦ z.left)
      (hspR_lie_B_Y (R := R) i0 i0 i0 i0)
    simpa [hspRB_def, hspRY_def, hspRX_def, LieAlgebra.SemiDirectSum.lie_eq_mk,
      LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk] using h
  have hLA_X : spLeftDerivation R n (spA i0 i0) (heisX i0 i0) =
      -(heisX i0 i0 : MatrixHeisenberg R n) := by
    have h := congrArg (fun z : HspLeftLieAlgebra R n ↦ z.left)
      (hspL_lie_A_X (R := R) i0 i0 i0 i0)
    simpa [hspLA_def, hspLX_def, LieAlgebra.SemiDirectSum.lie_eq_mk,
      LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk] using h
  have hLA_Y : spLeftDerivation R n (spA i0 i0) (heisY i0 i0) =
      (heisY i0 i0 : MatrixHeisenberg R n) := by
    have h := congrArg (fun z : HspLeftLieAlgebra R n ↦ z.left)
      (hspL_lie_A_Y (R := R) i0 i0 i0 i0)
    simpa [hspLA_def, hspLY_def, LieAlgebra.SemiDirectSum.lie_eq_mk,
      LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk] using h
  have hval := congrArg (fun D : LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n) ↦
    (D (heisY i0 i0)).X i0 i0) hzero
  rw [LieDerivation.commutator_apply, LieDerivation.zero_apply, hRB_Y, hLA_Y, hRB_Y,
    map_sub, map_neg, hLA_X, neg_neg] at hval
  simp only [MatrixHeisenberg.sub_X, MatrixHeisenberg.neg_X, MatrixHeisenberg.zero_X,
    heisX_X, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.single_apply,
    and_self, ↓reduceIte] at hval
  have h4eq : (4 : R) = 0 := by
    calc (4 : R) = (1 - -1) - (-1 - 1) := by ring
    _ = 0 := hval
  exact h4 h4eq

/-- Direct derivation-commutator obstruction for `b^L_{00}` and `b^R_{00}`: for every `n ≥ 1` and
commutative ring `R` with `(4 : R) ≠ 0`, `[b^L_{00}, b^R_{00}](Y_{00}) = -4 Y_{00} ≠ 0`. -/
theorem hsp_two_sided_jacobi_obstruction_bL_bR {R : Type*} [CommRing R] (h4 : (4 : R) ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    ⁅spLeftDerivation R n (spB ⟨0, hn⟩ ⟨0, hn⟩),
      spRightDerivation R n (spB ⟨0, hn⟩ ⟨0, hn⟩)⁆ ≠ 0 := by
  intro hzero
  let i0 : Fin n := ⟨0, hn⟩
  have hRB_Y : spRightDerivation R n (spB i0 i0) (heisY i0 i0) =
      -(heisX i0 i0 : MatrixHeisenberg R n) - heisX i0 i0 := by
    have h := congrArg (fun z : HspRightLieAlgebra R n ↦ z.left)
      (hspR_lie_B_Y (R := R) i0 i0 i0 i0)
    simpa [hspRB_def, hspRY_def, hspRX_def, LieAlgebra.SemiDirectSum.lie_eq_mk,
      LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk] using h
  have hLB_X : spLeftDerivation R n (spB i0 i0) (heisX i0 i0) =
      (heisY i0 i0 : MatrixHeisenberg R n) + heisY i0 i0 := by
    have h := congrArg (fun z : HspLeftLieAlgebra R n ↦ z.left)
      (hspL_lie_B_X (R := R) i0 i0 i0 i0)
    simpa [hspLB_def, hspLX_def, hspLY_def, LieAlgebra.SemiDirectSum.lie_eq_mk,
      LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk] using h
  have hLB_Y : spLeftDerivation R n (spB i0 i0) (heisY i0 i0) = 0 := by
    have h := congrArg (fun z : HspLeftLieAlgebra R n ↦ z.left)
      (hspL_lie_B_Y (R := R) i0 i0 i0 i0)
    simpa [hspLB_def, hspLY_def, LieAlgebra.SemiDirectSum.lie_eq_mk,
      LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk] using h
  have hval := congrArg (fun D : LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n) ↦
    (D (heisY i0 i0)).Y i0 i0) hzero
  rw [LieDerivation.commutator_apply, LieDerivation.zero_apply, hRB_Y, hLB_Y, map_zero, sub_zero,
    map_sub, map_neg, hLB_X] at hval
  simp only [MatrixHeisenberg.sub_Y, MatrixHeisenberg.neg_Y, MatrixHeisenberg.add_Y,
    MatrixHeisenberg.zero_Y, heisY_Y, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
    Matrix.zero_apply, Matrix.single_apply, and_self, ↓reduceIte] at hval
  have hneg4 : -(4 : R) = 0 := by
    calc -(4 : R) = -(1 + 1) - (1 + 1) := by ring
    _ = 0 := hval
  exact h4 (neg_eq_zero.mp hneg4)

/-- Representation-independent Jacobi disproof of the two-sided presentation `main.tex:1361–1390`:
in ANY `R`-Lie algebra `L` containing elements `aL, bR, X, Y` satisfying the `i = j = k = l = 0`
commutation relations `[a^L, b^R] = 0`, `[a^L, X] = -X`, `[a^L, Y] = Y`, and
`[b^R, Y] = -2 X` (`main.tex` eqs. `(1002)`, `(1006)`, `(1007)`, `(1379)`), the Jacobi identity
forces `4 • X = 0` (hence `X = 0` over `ℝ` or `ℂ`). -/
theorem hsp_two_sided_no_lie_algebra {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (aL bR X Y : L)
    (h_ab : ⁅aL, bR⁆ = 0)
    (h_aX : ⁅aL, X⁆ = -X)
    (h_aY : ⁅aL, Y⁆ = Y)
    (h_bY : ⁅bR, Y⁆ = -(2 : R) • X) :
    (4 : R) • X = 0 := by
  have hjac := lie_lie aL bR Y
  rw [h_ab, zero_lie, h_bY, h_aY, lie_smul, neg_smul, h_aX, smul_neg, neg_neg, h_bY, neg_smul,
    sub_neg_eq_add] at hjac
  have h4 : (4 : R) • X = (2 : R) • X + (2 : R) • X := by
    rw [← add_smul]; norm_num
  rw [h4]
  exact hjac.symm

/-- Non-vacuity witness for the repaired Section 5 Lie-algebra extensions: for every `n ≥ 1`,
`HspLeftLieAlgebra ℝ n`, `HspRightLieAlgebra ℝ n`, `HspSoLieAlgebra ℝ n`, and `HuLieAlgebra n`
all have nontrivial Heisenberg brackets (`⁅X_{00}, Y_{00}⁆ = C ≠ 0`). -/
theorem hsp_repaired_extensions_nonempty {n : ℕ} (hn : 0 < n) :
    (⁅(hspLX (R := ℝ) ⟨0, hn⟩ ⟨0, hn⟩), hspLY (R := ℝ) ⟨0, hn⟩ ⟨0, hn⟩⁆ ≠ 0) ∧
    (⁅(hspRX (R := ℝ) ⟨0, hn⟩ ⟨0, hn⟩), hspRY (R := ℝ) ⟨0, hn⟩ ⟨0, hn⟩⁆ ≠ 0) ∧
    (⁅LieAlgebra.SemiDirectSum.inl (spLeftSoRightDerivation ℝ n)
        (heisX (R := ℝ) ⟨0, hn⟩ ⟨0, hn⟩),
      LieAlgebra.SemiDirectSum.inl (spLeftSoRightDerivation ℝ n)
        (heisY (R := ℝ) ⟨0, hn⟩ ⟨0, hn⟩)⁆ ≠ 0) ∧
    (⁅LieAlgebra.SemiDirectSum.inl (uProdDerivation n) (heisX (R := ℂ) ⟨0, hn⟩ ⟨0, hn⟩),
      LieAlgebra.SemiDirectSum.inl (uProdDerivation n) (heisY (R := ℂ) ⟨0, hn⟩ ⟨0, hn⟩)⁆ ≠ 0) := by
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun z : HspLeftLieAlgebra ℝ n ↦ z.left.C) h
    rw [hspLX_def, hspLY_def, ← LieHom.map_lie, heis_lie_X_Y (R := ℝ)] at hc
    simp at hc
  · intro h
    have hc := congrArg (fun z : HspRightLieAlgebra ℝ n ↦ z.left.C) h
    rw [hspRX_def, hspRY_def, ← LieHom.map_lie, heis_lie_X_Y (R := ℝ)] at hc
    simp at hc
  · intro h
    have hc := congrArg (fun z : HspSoLieAlgebra ℝ n ↦ z.left.C) h
    rw [← LieHom.map_lie, heis_lie_X_Y (R := ℝ)] at hc
    simp at hc
  · intro h
    have hc := congrArg (fun z : HuLieAlgebra n ↦ z.left.C) h
    rw [← LieHom.map_lie, heis_lie_X_Y (R := ℂ)] at hc
    simp at hc

end Erratum4_TwoSidedHspObstruction

/-! ### 5. Section 5 (`main.tex:1448–1460`, Lemma 5.1 `\label{LEM1}`): Weyl shift & right signs -/

section Erratum5_SymplecticOscillator

/-- In `LocalizedHspLeftUEA K 1` (`2` invertible), the unshifted left generator
`â^L_lit = a^L_{00} - C⁻¹ X_{00} Y_{00}` from `main.tex:1448` satisfies
`[b̂^L_{00}, ĉ^L_{00}] = 4 • â^L_lit + 2 • 1` instead of `4 • â^L_lit` (missing the Weyl-ordering
shift `+(n/2) δ_{ij}`). -/
theorem sp_oscillator_unsymmetrized_commutator_identity {K : Type*} [CommRing K]
    [Invertible (2 : K)] :
    let aHatLit : LocalizedHspLeftUEA K 1 :=
      locHspLA K 1 0 0 - hspLCInv K 1 * (locHspLX K 1 0 0 * locHspLY K 1 0 0)
    let bHat : LocalizedHspLeftUEA K 1 := hspLeftOscillatorBHat K 1 0 0
    let cHat : LocalizedHspLeftUEA K 1 := hspLeftOscillatorCHat K 1 0 0
    bHat * cHat - cHat * bHat = (4 : K) • aHatLit + (2 : K) • (1 : LocalizedHspLeftUEA K 1) := by
  intro aHatLit bHat cHat
  have hcomm : bHat * cHat - cHat * bHat = (4 : K) • hspLeftOscillatorAHat K 1 0 0 := by
    apply (hspLeftUEAFactorizationEquiv K 1).injective
    rw [map_sub, map_mul, map_mul, map_smul,
      hspLeftUEAFactorizationEquiv_oscillatorBHat,
      hspLeftUEAFactorizationEquiv_oscillatorCHat,
      hspLeftUEAFactorizationEquiv_oscillatorAHat,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      ← TensorProduct.sub_tmul]
    have hlie : UniversalEnvelopingAlgebra.ι K (spB (R := K) (0 : Fin 1) 0) *
          UniversalEnvelopingAlgebra.ι K (spC (R := K) (0 : Fin 1) 0) -
        UniversalEnvelopingAlgebra.ι K (spC (R := K) (0 : Fin 1) 0) *
          UniversalEnvelopingAlgebra.ι K (spB (R := K) (0 : Fin 1) 0) =
        (4 : K) • UniversalEnvelopingAlgebra.ι K (spA (R := K) (0 : Fin 1) 0) := by
      let _ := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra K
        (LieAlgebra.Symplectic.sp (Fin 1) K))
      have h1 := ((UniversalEnvelopingAlgebra.ι K).map_lie
        (spB (R := K) (0 : Fin 1) 0) (spC (R := K) (0 : Fin 1) 0)).symm
      rw [Ring.lie_def] at h1
      rw [h1, sp_lie_B_C (R := K) (0 : Fin 1) 0 0 0]
      simp only [↓reduceIte, map_add]
      rw [show (4 : K) = 1 + 1 + 1 + 1 by norm_num]
      simp [add_smul]
    rw [hlie, TensorProduct.smul_tmul']
  have haHat : hspLeftOscillatorAHat K 1 0 0 =
      aHatLit + (⅟(2 : K)) • (1 : LocalizedHspLeftUEA K 1) := by
    rw [hspLeftOscillatorAHat_def]
    simp [aHatLit]
  rw [hcomm, haHat, smul_add, smul_smul]
  have h42 : (4 : K) * ⅟(2 : K) = 2 := by
    calc (4 : K) * ⅟(2 : K) = (2 : K) * ((2 : K) * ⅟(2 : K)) := by ring
    _ = 2 := by rw [mul_invOf_self, mul_one]
  rw [h42]

/-- Over `ℝ`, the unshifted `[b̂^L_{00}, ĉ^L_{00}]` genuinely fails to equal `4 • â^L_lit` in
`LocalizedHspLeftUEA ℝ 1` (witnessed by lifting `schwartzHspLeftRep 1 1 one_ne_zero` through the
central Ore localization). -/
theorem sp_oscillator_unsymmetrized_commutator_counterexample :
    let aHatLit : LocalizedHspLeftUEA ℝ 1 :=
      locHspLA ℝ 1 0 0 - hspLCInv ℝ 1 * (locHspLX ℝ 1 0 0 * locHspLY ℝ 1 0 0)
    let bHat : LocalizedHspLeftUEA ℝ 1 := hspLeftOscillatorBHat ℝ 1 0 0
    let cHat : LocalizedHspLeftUEA ℝ 1 := hspLeftOscillatorCHat ℝ 1 0 0
    bHat * cHat - cHat * bHat ≠ (4 : ℝ) • aHatLit := by
  intro aHatLit bHat cHat hEq
  have hid := sp_oscillator_unsymmetrized_commutator_identity (K := ℝ)
  have h2zero : (2 : ℝ) • (1 : LocalizedHspLeftUEA ℝ 1) = 0 := by
    have h : (4 : ℝ) • aHatLit + (2 : ℝ) • (1 : LocalizedHspLeftUEA ℝ 1) = (4 : ℝ) • aHatLit :=
      hid.symm.trans hEq
    exact add_left_cancel (h.trans (add_zero _).symm)
  -- Lift `schwartzHspLeftRep 1 1 one_ne_zero` to `LocalizedHspLeftUEA ℝ 1` to prove `2 • 1 ≠ 0`.
  let ρU : UniversalEnvelopingAlgebra ℝ (HspLeftLieAlgebra ℝ 1) →ₐ[ℝ]
      Module.End ℂ 𝓢(Matrix (Fin 1) (Fin 1) ℝ, ℂ) :=
    UniversalEnvelopingAlgebra.lift ℝ (schwartzHspLeftRep 1 1 one_ne_zero)
  let uC : (Module.End ℂ 𝓢(Matrix (Fin 1) (Fin 1) ℝ, ℂ))ˣ :=
    ⟨(schwartzMatC 1 1).toLinearMap, (-Complex.I) • LinearMap.id,
      by
        ext f x
        change schwartzMatC 1 1 ((-Complex.I) • f) x = f x
        rw [schwartzMatC_apply]
        change (Complex.I * (1 : ℂ)) * ((-Complex.I) * f x) = f x
        rw [mul_one, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul],
      by
        ext f x
        change (-Complex.I) * schwartzMatC 1 1 f x = f x
        rw [schwartzMatC_apply]
        change (-Complex.I) * ((Complex.I * (1 : ℂ)) * f x) = f x
        rw [mul_one, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]⟩
  have huC : ρU (hspLeftUEACentral ℝ 1) = uC := by
    rw [hspLeftUEACentral_def]
    change UniversalEnvelopingAlgebra.lift ℝ (schwartzHspLeftRep 1 1 one_ne_zero)
      (UniversalEnvelopingAlgebra.ι ℝ hspLC) = (schwartzMatC 1 1).toLinearMap
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, schwartzHspLeftRep_hspLC]
  let ρLoc : LocalizedHspLeftUEA ℝ 1 →ₐ[ℝ] Module.End ℂ 𝓢(Matrix (Fin 1) (Fin 1) ℝ, ℂ) :=
    centralOreLiftAlgHom ℝ ρU (centralPowersUnitHom ρU.toMonoidHom uC huC)
      (fun s ↦ (centralPowersUnitHom_coe ρU.toMonoidHom uC huC s).symm)
  have hmap := congrArg (fun z ↦ (ρLoc z) (matrixGaussian 1 1 one_pos) 0) h2zero
  rw [map_smul ρLoc, map_one ρLoc, map_zero ρLoc] at hmap
  change (2 : ℝ) • matrixGaussian 1 1 one_pos 0 = 0 at hmap
  rw [matrixGaussian_apply] at hmap
  simp only [Matrix.transpose_zero, Matrix.trace_zero, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, Complex.real_smul, mul_one] at hmap
  norm_num at hmap

/-- In `LocalizedHspRightUEA K 1`, the literal right generator
`b̂^R_lit = b^R_{00} - C⁻¹ X_{00}²` from `main.tex:1454` fails to commute with `Y_{00}`:
`[b̂^R_lit, Y_{00}] = -(4 : K) • X_{00}` (instead of `0`; compare the repaired sign in
`hspRightOscillatorBHat`). -/
theorem sp_right_oscillator_sign_counterexample {K : Type*} [CommRing K] :
    let bHatLit : LocalizedHspRightUEA K 1 :=
      locHspRB K 1 0 0 - hspRCInv K 1 * (locHspRX K 1 0 0 * locHspRX K 1 0 0)
    bHatLit * locHspRY K 1 0 0 - locHspRY K 1 0 0 * bHatLit = -(4 : K) • locHspRX K 1 0 0 := by
  intro bHatLit
  have hBY : locHspRB K 1 0 0 * locHspRY K 1 0 0 - locHspRY K 1 0 0 * locHspRB K 1 0 0 =
      -(2 : K) • locHspRX K 1 0 0 := by
    rw [locHspRB_def, locHspRY_def, localizedUEAIota_comm, hspR_lie_B_Y (R := K) (0 : Fin 1) 0 0 0]
    simp only [↓reduceIte, neg_smul, one_smul, map_sub, map_neg, locHspRX_def]
    rw [two_smul, neg_add, sub_eq_add_neg]
  have hXY : locHspRX K 1 0 0 * locHspRY K 1 0 0 - locHspRY K 1 0 0 * locHspRX K 1 0 0 =
      locHspRC K 1 := by
    rw [locHspRX_def, locHspRY_def, localizedUEAIota_comm, hspRX_def, hspRY_def,
      ← LieHom.map_lie, heis_lie_X_Y (R := K)]
    simp [hspRC_def, locHspRC_def]
  have hCX : locHspRC K 1 * locHspRX K 1 0 0 = locHspRX K 1 0 0 * locHspRC K 1 := by
    apply sub_eq_zero.mp
    rw [locHspRC_def, locHspRX_def, localizedUEAIota_comm, hspR_lie_C_left, map_zero]
  have hCY : locHspRC K 1 * locHspRY K 1 0 0 = locHspRY K 1 0 0 * locHspRC K 1 := by
    apply sub_eq_zero.mp
    rw [locHspRC_def, locHspRY_def, localizedUEAIota_comm, hspR_lie_C_left, map_zero]
  have hCInvY : hspRCInv K 1 * locHspRY K 1 0 0 = locHspRY K 1 0 0 * hspRCInv K 1 := by
    calc
      hspRCInv K 1 * locHspRY K 1 0 0
          = hspRCInv K 1 * (locHspRY K 1 0 0 * (locHspRC K 1 * hspRCInv K 1)) := by
              rw [locHspRC_mul_hspRCInv, mul_one]
      _ = hspRCInv K 1 * (locHspRC K 1 * locHspRY K 1 0 0) * hspRCInv K 1 := by
            rw [← mul_assoc (locHspRY K 1 0 0), ← hCY]; simp only [mul_assoc]
      _ = (hspRCInv K 1 * locHspRC K 1) * locHspRY K 1 0 0 * hspRCInv K 1 := by
            simp only [mul_assoc]
      _ = locHspRY K 1 0 0 * hspRCInv K 1 := by rw [hspRCInv_mul_locHspRC, one_mul]
  have hXXY : locHspRX K 1 0 0 * locHspRX K 1 0 0 * locHspRY K 1 0 0 -
      locHspRY K 1 0 0 * (locHspRX K 1 0 0 * locHspRX K 1 0 0) =
      (2 : K) • (locHspRC K 1 * locHspRX K 1 0 0) := by
    calc
      locHspRX K 1 0 0 * locHspRX K 1 0 0 * locHspRY K 1 0 0 -
          locHspRY K 1 0 0 * (locHspRX K 1 0 0 * locHspRX K 1 0 0)
          = locHspRX K 1 0 0 * (locHspRX K 1 0 0 * locHspRY K 1 0 0 -
              locHspRY K 1 0 0 * locHspRX K 1 0 0) +
            (locHspRX K 1 0 0 * locHspRY K 1 0 0 -
              locHspRY K 1 0 0 * locHspRX K 1 0 0) * locHspRX K 1 0 0 := by
              simp only [mul_sub, sub_mul, mul_assoc]; abel
      _ = locHspRX K 1 0 0 * locHspRC K 1 + locHspRC K 1 * locHspRX K 1 0 0 := by rw [hXY]
      _ = (2 : K) • (locHspRC K 1 * locHspRX K 1 0 0) := by rw [← hCX, two_smul]
  have hCInvXXY :
      hspRCInv K 1 * (locHspRX K 1 0 0 * locHspRX K 1 0 0) * locHspRY K 1 0 0 -
        locHspRY K 1 0 0 * (hspRCInv K 1 * (locHspRX K 1 0 0 * locHspRX K 1 0 0)) =
      (2 : K) • locHspRX K 1 0 0 := by
    calc
      hspRCInv K 1 * (locHspRX K 1 0 0 * locHspRX K 1 0 0) * locHspRY K 1 0 0 -
          locHspRY K 1 0 0 * (hspRCInv K 1 * (locHspRX K 1 0 0 * locHspRX K 1 0 0))
          = hspRCInv K 1 * (locHspRX K 1 0 0 * locHspRX K 1 0 0 * locHspRY K 1 0 0 -
              locHspRY K 1 0 0 * (locHspRX K 1 0 0 * locHspRX K 1 0 0)) := by
              rw [mul_sub]
              congr 1
              · simp only [mul_assoc]
              · rw [← mul_assoc (locHspRY K 1 0 0), ← hCInvY]; simp only [mul_assoc]
      _ = hspRCInv K 1 * ((2 : K) • (locHspRC K 1 * locHspRX K 1 0 0)) := by rw [hXXY]
      _ = (2 : K) • ((hspRCInv K 1 * locHspRC K 1) * locHspRX K 1 0 0) := by
            rw [mul_smul_comm, mul_assoc]
      _ = (2 : K) • locHspRX K 1 0 0 := by rw [hspRCInv_mul_locHspRC, one_mul]
  calc
    bHatLit * locHspRY K 1 0 0 - locHspRY K 1 0 0 * bHatLit
        = (locHspRB K 1 0 0 * locHspRY K 1 0 0 - locHspRY K 1 0 0 * locHspRB K 1 0 0) -
          (hspRCInv K 1 * (locHspRX K 1 0 0 * locHspRX K 1 0 0) * locHspRY K 1 0 0 -
            locHspRY K 1 0 0 * (hspRCInv K 1 * (locHspRX K 1 0 0 * locHspRX K 1 0 0))) := by
            simp only [bHatLit, sub_mul, mul_sub]; abel
    _ = -(2 : K) • locHspRX K 1 0 0 - (2 : K) • locHspRX K 1 0 0 := by rw [hBY, hCInvXXY]
    _ = -(4 : K) • locHspRX K 1 0 0 := by
          rw [neg_smul, neg_smul, sub_eq_add_neg, ← neg_add, ← add_smul]
          norm_num

end Erratum5_SymplecticOscillator

/-! ### 6. Section 5 (`main.tex:1489–1497`): right symplectic operator sign errors -/

section Erratum6_RightSchwartzSign

/-- On `𝓢(Mat_1(ℝ), ℂ)` for any `c > 0`, the literal right symplectic operator
`b^R_{00} = (i / c) x_{00}²` (`main.tex:1489`, `schwartzMatBR`) satisfies
`[b^R_{00}, Y_{00}] = +(2 : ℂ) • X_{00}` rather than `-(2 : ℂ) • X_{00}` required by
`main.tex:1379`, whereas the sign-corrected `schwartzMatBRCorrected` satisfies
`-(2 : ℂ) • X_{00}`. -/
theorem sp_right_schwartz_sign_counterexample (c : ℝ) (hc : 0 < c) :
    ((schwartzMatBR 1 c 0 0).comp (schwartzMatY 1 c 0 0) -
        (schwartzMatY 1 c 0 0).comp (schwartzMatBR 1 c 0 0) =
      (2 : ℂ) • schwartzMatX 1 0 0) ∧
    ((schwartzMatBR 1 c 0 0).comp (schwartzMatY 1 c 0 0) -
        (schwartzMatY 1 c 0 0).comp (schwartzMatBR 1 c 0 0) ≠
      -(2 : ℂ) • schwartzMatX 1 0 0) ∧
    ((schwartzMatBRCorrected 1 c 0 0).comp (schwartzMatY 1 c 0 0) -
        (schwartzMatY 1 c 0 0).comp (schwartzMatBRCorrected 1 c 0 0) =
      -(2 : ℂ) • schwartzMatX 1 0 0) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hMD :
      (schwartzCoordMul 1 0 0).comp (schwartzPDeriv 1 0 0) -
        (schwartzPDeriv 1 0 0).comp (schwartzCoordMul 1 0 0) =
      -(ContinuousLinearMap.id ℂ _) := by
    have h := schwartzPDeriv_comp_coordMul 1 0 0 0 0
    simp only [and_self, ↓reduceIte, one_smul] at h
    rw [← h, neg_sub]
  have hMMD :
      ((schwartzCoordMul 1 0 0).comp (schwartzCoordMul 1 0 0)).comp (schwartzPDeriv 1 0 0) -
        (schwartzPDeriv 1 0 0).comp ((schwartzCoordMul 1 0 0).comp (schwartzCoordMul 1 0 0)) =
      -(2 : ℂ) • schwartzCoordMul 1 0 0 := by
    have hstep :
        ((schwartzCoordMul 1 0 0).comp (schwartzCoordMul 1 0 0)).comp (schwartzPDeriv 1 0 0) -
          (schwartzPDeriv 1 0 0).comp ((schwartzCoordMul 1 0 0).comp (schwartzCoordMul 1 0 0)) =
        (schwartzCoordMul 1 0 0).comp
            ((schwartzCoordMul 1 0 0).comp (schwartzPDeriv 1 0 0) -
              (schwartzPDeriv 1 0 0).comp (schwartzCoordMul 1 0 0)) +
          ((schwartzCoordMul 1 0 0).comp (schwartzPDeriv 1 0 0) -
            (schwartzPDeriv 1 0 0).comp (schwartzCoordMul 1 0 0)).comp
            (schwartzCoordMul 1 0 0) := by
      simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_assoc]
      abel
    rw [hstep, hMD]
    simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, neg_smul, two_smul]
    abel
  have hpos :
      (schwartzMatBR 1 c 0 0).comp (schwartzMatY 1 c 0 0) -
        (schwartzMatY 1 c 0 0).comp (schwartzMatBR 1 c 0 0) =
      (2 : ℂ) • schwartzMatX 1 0 0 := by
    rw [schwartzMatBR_def, schwartzMatY_def, schwartzMatX_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
    have hcoeff : Complex.I / (c : ℂ) * -(c : ℂ) = -Complex.I := by field_simp [hc']
    have hcoeff' : -(c : ℂ) * (Complex.I / (c : ℂ)) = -Complex.I := by field_simp [hc']
    rw [hcoeff, hcoeff', ← smul_sub, hMMD, smul_smul]
    have hmul : -Complex.I * -(2 : ℂ) = (2 : ℂ) * Complex.I := by ring
    rw [hmul, ← smul_smul]
  refine ⟨hpos, ?_, ?_⟩
  · intro hneg
    have hXzero : schwartzMatX 1 0 0 = 0 := by
      have heq := hpos.symm.trans hneg
      have hsub : (2 : ℂ) • schwartzMatX 1 0 0 - -(2 : ℂ) • schwartzMatX 1 0 0 = 0 :=
        sub_eq_zero.mpr heq
      rw [neg_smul, sub_neg_eq_add, ← add_smul] at hsub
      norm_num at hsub
      exact hsub
    have heval := congrArg (fun T : 𝓢(Matrix (Fin 1) (Fin 1) ℝ, ℂ) →L[ℂ]
        𝓢(Matrix (Fin 1) (Fin 1) ℝ, ℂ) ↦ T (matrixGaussian 1 c hc) 1) hXzero
    simp only [zero_apply, schwartzMatX_apply, Matrix.one_apply_eq, Complex.ofReal_one, mul_one,
      matrixGaussian_apply] at heval
    have hne : Complex.I *
        Complex.exp (-(1 / (2 * (c : ℂ))) *
          (((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ).trace : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
    exact hne heval
  · rw [schwartzMatBRCorrected_def, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
      neg_sub_neg, ← neg_sub, hpos, neg_smul]

end Erratum6_RightSchwartzSign

/-! ### 7. Section 5 (`main.tex:1582–1607`, Definition `SPsphvec`): metaplectic shift -/

section Erratum7_MetaplecticShift

/-- Counterexample to `main.tex:1586, 1601` (Definition `SPsphvec`): for every `n ≥ 1`, `c > 0`,
and diagonal index `i : Fin n`, the Gaussian spherical vector `φ` is NOT annihilated by
`b^L_{ii} - c^L_{ii}`; instead `(b^L_{ii} - c^L_{ii}) φ = -(i n) φ ≠ 0`. -/
theorem sp_spherical_gaussian_metaplectic_shift {n : ℕ} (hn : 0 < n) (c : ℝ) (hc : 0 < c)
    (i : Fin n) :
    (schwartzMatBL n c i i - schwartzMatCL n c i i) (matrixGaussian n c hc) =
      -(Complex.I * (n : ℂ)) • matrixGaussian n c hc ∧
    (schwartzMatBL n c i i - schwartzMatCL n c i i) (matrixGaussian n c hc) ≠ 0 := by
  refine ⟨schwartzMatBL_sub_CL_matrixGaussian_diag n c hc i, ?_⟩
  rw [schwartzMatBL_sub_CL_matrixGaussian_diag]
  intro hzero
  have heval := congrArg (fun f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) ↦ f 0) hzero
  simp only [smul_apply, zero_apply, smul_eq_mul, matrixGaussian_apply,
    Matrix.transpose_zero, Matrix.trace_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, neg_eq_zero] at heval
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact mul_ne_zero Complex.I_ne_zero hn' heval

/-- Right-sided companion to `sp_spherical_gaussian_metaplectic_shift`: for every `n ≥ 1`,
`c > 0`, and diagonal index `i : Fin n`, `(b^R_{ii} - c^R_{ii}) φ = (i n) φ ≠ 0`. -/
theorem sp_spherical_gaussian_right_metaplectic_shift {n : ℕ} (hn : 0 < n) (c : ℝ) (hc : 0 < c)
    (i : Fin n) :
    (schwartzMatBR n c i i - schwartzMatCR n c i i) (matrixGaussian n c hc) =
      (Complex.I * (n : ℂ)) • matrixGaussian n c hc ∧
    (schwartzMatBR n c i i - schwartzMatCR n c i i) (matrixGaussian n c hc) ≠ 0 := by
  refine ⟨schwartzMatBR_sub_CR_matrixGaussian_diag n c hc i, ?_⟩
  rw [schwartzMatBR_sub_CR_matrixGaussian_diag]
  intro hzero
  have heval := congrArg (fun f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) ↦ f 0) hzero
  simp only [smul_apply, zero_apply, smul_eq_mul, matrixGaussian_apply,
    Matrix.transpose_zero, Matrix.trace_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one] at heval
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact mul_ne_zero Complex.I_ne_zero hn' heval

end Erratum7_MetaplecticShift

/-! ### 8. Section 5 (`main.tex:1610–1636`, Definition `SPwhitvec`): Whittaker inconsistency -/

section Erratum8_WhittakerInconsistency

/-- Representation-independent algebraic disproof of Definition `SPwhitvec` (`main.tex:1615–1619`):
in ANY `R`-module `V` with linear operators `bL, cR, X, Y, C` satisfying the `i = j = k = l = 0`
commutation relations `[b^L, X] = 2 Y`, `[c^R, X] = -2 Y`, `[X, Y] = C` (`main.tex` eqs.
`(1372)`, `(1381)`, `(1389)`), any eigenvector `ψ` with `X ψ = λ • ψ` and `(b^L - c^R) ψ = 0`
satisfies `4 • Y ψ = 0` and `4 • C ψ = 0` (forcing `ψ = 0` whenever `C` acts by a nonzero scalar
over `ℂ`). -/
theorem sp_whittaker_algebraic_inconsistency {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (bL cR X Y C : Module.End R V)
    (h_bX : bL ∘ₗ X - X ∘ₗ bL = (2 : R) • Y)
    (h_cX : cR ∘ₗ X - X ∘ₗ cR = -(2 : R) • Y)
    (h_XY : X ∘ₗ Y - Y ∘ₗ X = C)
    (ψ : V) (μ : R)
    (hXψ : X ψ = μ • ψ)
    (hbcψ : (bL - cR) ψ = 0) :
    (4 : R) • (Y ψ) = 0 ∧ (4 : R) • (C ψ) = 0 := by
  have hdiff : (bL - cR) ∘ₗ X - X ∘ₗ (bL - cR) = (4 : R) • Y := by
    have hcalc : (bL - cR) ∘ₗ X - X ∘ₗ (bL - cR) =
        (bL ∘ₗ X - X ∘ₗ bL) - (cR ∘ₗ X - X ∘ₗ cR) := by
      ext v
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      abel
    rw [hcalc, h_bX, h_cX, neg_smul, sub_neg_eq_add, ← add_smul]
    norm_num
  have h4Y : (4 : R) • (Y ψ) = 0 := by
    have hev := congrArg (fun T : Module.End R V ↦ T ψ) hdiff
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hXψ, hbcψ,
      map_smul, map_zero, smul_zero, sub_zero] at hev
    exact hev.symm
  refine ⟨h4Y, ?_⟩
  have hCeval := congrArg (fun T : Module.End R V ↦ (4 : R) • T ψ) h_XY
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, smul_sub, ← map_smul, h4Y, map_zero,
    hXψ] at hCeval
  rw [map_smul, map_smul, smul_comm (4 : R) μ, h4Y, smul_zero, sub_zero, map_smul] at hCeval
  exact hCeval.symm

private lemma pderiv_coordMul_apply {n : ℕ} (a b p q : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) :
    schwartzPDeriv n a b (schwartzCoordMul n p q f) =
      schwartzCoordMul n p q (schwartzPDeriv n a b f) +
        (if a = p ∧ b = q then (1 : ℂ) else 0) • f := by
  have h := congrArg (fun T ↦ T f) (schwartzPDeriv_comp_coordMul n a b p q)
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply] at h
  exact eq_add_of_sub_eq' h

/-- Analytic disproof of `main.tex:1619, 1631` (Definition `SPwhitvec`) on the matrix Dirac-delta
distribution `δ_I = matrixWhittakerDist 2` for every `c > 0`, even using the paper's literal
operator `schwartzMatCR`: for the Schwartz test function `f = x_{00} x_{10} φ`,
`⟨δ_I, (b^L_{01} - c^R_{01}) f⟩ = (i c) φ(I) ≠ 0`. -/
theorem sp_whittaker_delta_counterexample (c : ℝ) (hc : 0 < c) :
    ∃ f : 𝓢(Matrix (Fin 2) (Fin 2) ℝ, ℂ),
      matrixWhittakerDist 2 ((schwartzMatBL 2 c 0 1 - schwartzMatCR 2 c 0 1) f) ≠ 0 := by
  let φ : 𝓢(Matrix (Fin 2) (Fin 2) ℝ, ℂ) := matrixGaussian 2 c hc
  let f : 𝓢(Matrix (Fin 2) (Fin 2) ℝ, ℂ) := schwartzCoordMul 2 0 0 (schwartzCoordMul 2 1 0 φ)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨f, ?_⟩
  rw [matrixWhittakerDist_apply]
  change schwartzMatBL 2 c 0 1 f 1 - schwartzMatCR 2 c 0 1 f 1 ≠ 0
  rw [schwartzMatBL_apply, schwartzMatCR_apply]
  have h00_10 : schwartzPDeriv 2 0 0 (schwartzPDeriv 2 1 0 f) 1 =
      (1 - 1 / (c : ℂ)) * φ 1 := by
    have h1 : schwartzPDeriv 2 1 0 f =
        schwartzCoordMul 2 0 0 (φ + schwartzCoordMul 2 1 0 (schwartzPDeriv 2 1 0 φ)) := by
      simp only [f]
      rw [pderiv_coordMul_apply, pderiv_coordMul_apply]
      simp [add_comm]
    rw [h1, pderiv_coordMul_apply]
    simp only [and_self, ↓reduceIte, one_smul, add_apply, schwartzCoordMul_apply,
      Matrix.one_apply_eq, Complex.ofReal_one, one_mul, map_add]
    rw [pderiv_coordMul_apply, schwartzPDeriv_matrixGaussian 2 c hc 0 0]
    simp only [smul_apply, schwartzCoordMul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne h10, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, one_mul,
      add_zero, smul_eq_mul, h01, false_and, ↓reduceIte, zero_smul]
    ring
  have h01_11 : schwartzPDeriv 2 0 1 (schwartzPDeriv 2 1 1 f) 1 = 0 := by
    have h1 : schwartzPDeriv 2 1 1 f =
        schwartzCoordMul 2 0 0 (schwartzCoordMul 2 1 0 (schwartzPDeriv 2 1 1 φ)) := by
      simp only [f]
      rw [pderiv_coordMul_apply, pderiv_coordMul_apply]
      simp [h10]
    rw [h1, pderiv_coordMul_apply, pderiv_coordMul_apply]
    simp [h01, h10, schwartzCoordMul_apply, Matrix.one_apply_ne h10]
  have h00_01 : schwartzPDeriv 2 0 0 (schwartzPDeriv 2 0 1 f) 1 = 0 := by
    have h1 : schwartzPDeriv 2 0 1 f =
        schwartzCoordMul 2 0 0 (schwartzCoordMul 2 1 0 (schwartzPDeriv 2 0 1 φ)) := by
      simp only [f]
      rw [pderiv_coordMul_apply, pderiv_coordMul_apply]
      simp [h01]
    rw [h1, pderiv_coordMul_apply, pderiv_coordMul_apply]
    simp [h01, schwartzCoordMul_apply, Matrix.one_apply_ne h10]
  have h10_11 : schwartzPDeriv 2 1 0 (schwartzPDeriv 2 1 1 f) 1 =
      -(1 / (c : ℂ)) * φ 1 := by
    have h1 : schwartzPDeriv 2 1 1 f =
        schwartzCoordMul 2 0 0 (schwartzCoordMul 2 1 0 (schwartzPDeriv 2 1 1 φ)) := by
      simp only [f]
      rw [pderiv_coordMul_apply, pderiv_coordMul_apply]
      simp [h10]
    rw [h1, pderiv_coordMul_apply, pderiv_coordMul_apply]
    simp only [h10, false_and, and_self, ↓reduceIte, zero_smul, add_zero, one_smul,
      schwartzCoordMul_apply, add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne h10,
      Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, zero_add]
    rw [schwartzPDeriv_matrixGaussian 2 c hc 1 1]
    simp only [smul_apply, schwartzCoordMul_apply, Matrix.one_apply_eq,
      Complex.ofReal_one, one_mul, smul_eq_mul]
    rfl
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h00_10, h01_11, h00_01, h10_11]
  have hsimp :
      Complex.I * (c : ℂ) * ((1 - 1 / (c : ℂ)) * φ 1 + 0) -
        Complex.I * (c : ℂ) * (0 + -(1 / (c : ℂ)) * φ 1) =
      Complex.I * (c : ℂ) * φ 1 := by
    ring
  rw [hsimp]
  refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')) ?_
  rw [matrixGaussian_apply]
  exact Complex.exp_ne_zero _

/-- Analytic disproof of `main.tex:1619, 1631` using the sign-corrected right operator
`schwartzMatCRCorrected` even in rank `n = 1` (`ℓ = 0`) for every `c > 0`: evaluated on the
Schwartz Gaussian `g = matrixGaussian 1 2`,
`⟨δ_I, (b^L_{00} - c^R_{00,corr}) g⟩ = -(i c / 2) e⁻¹/⁴ ≠ 0`. -/
theorem sp_whittaker_delta_counterexample_corrected (c : ℝ) (hc : 0 < c) :
    ∃ g : 𝓢(Matrix (Fin 1) (Fin 1) ℝ, ℂ),
      matrixWhittakerDist 1 ((schwartzMatBL 1 c 0 0 - schwartzMatCRCorrected 1 c 0 0) g) ≠ 0 := by
  let g : 𝓢(Matrix (Fin 1) (Fin 1) ℝ, ℂ) := matrixGaussian 1 2 (by norm_num)
  refine ⟨g, ?_⟩
  rw [matrixWhittakerDist_apply]
  change schwartzMatBL 1 c 0 0 g 1 - schwartzMatCRCorrected 1 c 0 0 g 1 ≠ 0
  rw [schwartzMatBL_apply, schwartzMatCRCorrected_apply, schwartzMatCR_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sub_neg_eq_add]
  have h2deriv : schwartzPDeriv 1 0 0 (schwartzPDeriv 1 0 0 g) 1 = -(1 / 4 : ℂ) * g 1 := by
    rw [schwartzPDeriv_matrixGaussian 1 2 (by norm_num) 0 0, map_smul, pderiv_coordMul_apply,
      schwartzPDeriv_matrixGaussian 1 2 (by norm_num) 0 0]
    simp only [and_self, ↓reduceIte, one_smul, smul_apply, add_apply,
      schwartzCoordMul_apply, Matrix.one_apply_eq, Complex.ofReal_one, one_mul, smul_eq_mul,
      Complex.ofReal_ofNat]
    ring
  rw [h2deriv]
  have hsimp :
      Complex.I * (c : ℂ) * (-(1 / 4 : ℂ) * g 1) +
        Complex.I * (c : ℂ) * (-(1 / 4 : ℂ) * g 1) =
      -(1 / 2 : ℂ) * Complex.I * (c : ℂ) * g 1 := by
    ring
  rw [hsimp]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hc.ne')) ?_
  rw [matrixGaussian_apply]
  exact Complex.exp_ne_zero _

end Erratum8_WhittakerInconsistency

end Papers.arxiv_2412_11604
