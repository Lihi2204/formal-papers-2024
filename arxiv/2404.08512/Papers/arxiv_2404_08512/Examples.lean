module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliz Akindji, Julia Slipantschuk, Oscar F.
   Bandtlow, Wolfram Just, "Convergence properties of dynamic mode decomposition for analytic
   interval maps", arXiv:2404.08512, https://arxiv.org/abs/2404.08512. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08512.CollocationError
public import Papers.arxiv_2404_08512.GramBounds
public import Papers.arxiv_2404_08512.TransferOperator

/-!
# Concrete Analytic Interval Map Examples and Exact EDMD Calculations

This module formalizes the analytical calculations for the concrete one-dimensional chaotic
interval maps discussed in Section 3 of Akindji, Slipantschuk, Bandtlow, and Just:

1. **Skewed doubling map `T_D` (Section 3.1)**:
   - Explicit `AnalyticFullBranchMap` instance `skewedDoublingBranchMap` and exact transfer
     operator action on the scaled monomial basis `(z / ρ)^n`: the matrix representation `L` is
     upper triangular with exact diagonal entries
     `λ_n = ((1 + a) / 2)^{n + 1} + ((1 - a) / 2)^{n + 1}`.
   - Exact finite-rank invariance `(1 - P_N) L P_N = 0` on both `HardyDisk ρ` and `Ell2`.
   - Exactness of infinite-node monomial EDMD: the matrix `edmdGMat T_D N` factorizes as
     `gramMat N * V_N⁻¹ * L_N * V_N`, so the lifted EDMD operator
     `V_N H_N† G_N V_N⁻¹` equals `L_N` identically (zero Galerkin error), and its characteristic
     polynomial splits over `{λ_n : 0 ≤ n < N}`.
2. **Interval Blaschke map `T_B` (Section 3.2)**:
   - Explicit definition of the symmetric nonlinear interval Blaschke map `T_B` for `μ ∈ (-1, 1)`
     and its two explicit inverse branches `φ_1, φ_2`.
   - Exact left-inverse identity `T_B (φ_ℓ x) = x` on `(-1, 1)` and right-inverse identity
     `φ_ℓ (T_B y) = y` on each open branch subinterval `(-1, 0)` and `(0, 1)`, together with
     invariance of `[-1, 1]`.
3. **Fourier-mode EDMD for the skewed doubling map (Section 3.3)**:
   - Exact closed-form evaluation of the infinite-node Fourier Gram matrix
     `H_{kℓ}^{Fourier} = δ_{kℓ}` and cross-correlation matrix `G_{kℓ}^{Fourier}` in terms of
     `Real.sinc` and complex phases.
   - Specialization to the symmetric doubling map `a = 0`: `G_{kℓ}^{Fourier} = (-1)^k` if
     `ℓ = 2 k` and `0` otherwise (exact wavenumber halving), yielding a single eigenvalue `1`
     at `k = 0` and degenerate eigenvalue `0` on every symmetric finite truncation `|k|, |ℓ| ≤ K`.

## Main declarations

- **Skewed doubling map exact spectral and EDMD theory**:
  `Papers.arxiv_2404_08512.skewedDoublingFun`,
  `Papers.arxiv_2404_08512.skewedDoublingBranchMap`,
  `Papers.arxiv_2404_08512.skewedDoublingEigenvalue`,
  `Papers.arxiv_2404_08512.skewedDoublingTransferMat`,
  `Papers.arxiv_2404_08512.skewedDoublingTransferMat_of_gt`,
  `Papers.arxiv_2404_08512.skewedDoublingTransferMat_diag`,
  `Papers.arxiv_2404_08512.skewedDoublingTransferOp`,
  `Papers.arxiv_2404_08512.skewedDoublingTransferOp_projN`,
  `Papers.arxiv_2404_08512.skewedDoublingScaleMat`,
  `Papers.arxiv_2404_08512.skewedDoublingScaleMatInv`,
  `Papers.arxiv_2404_08512.edmdGMat_skewedDoubling_eq`,
  `Papers.arxiv_2404_08512.skewedDoubling_edmd_exact_matrix`,
  `Papers.arxiv_2404_08512.skewedDoubling_edmd_exact_ell2`,
  `Papers.arxiv_2404_08512.charpoly_skewedDoublingTransferMat`,
  `Papers.arxiv_2404_08512.charpoly_skewedDoubling_edmd`.
- **Interval Blaschke map**:
  `Papers.arxiv_2404_08512.blaschkeMap`, `Papers.arxiv_2404_08512.blaschkeBranch`,
  `Papers.arxiv_2404_08512.blaschkeMap_mapsTo_Icc`,
  `Papers.arxiv_2404_08512.blaschkeBranch_mapsTo_Ioo`,
  `Papers.arxiv_2404_08512.blaschkeMap_comp_blaschkeBranch`,
  `Papers.arxiv_2404_08512.blaschkeBranch_comp_blaschkeMap`.
- **Fourier-mode EDMD for the skewed doubling map**:
  `Papers.arxiv_2404_08512.fourierGramEntry`, `Papers.arxiv_2404_08512.fourierCrossEntry`,
  `Papers.arxiv_2404_08512.fourierGramEntry_eq`,
  `Papers.arxiv_2404_08512.fourierCrossEntry_skewedDoubling_eq`,
  `Papers.arxiv_2404_08512.fourierCrossEntry_doubling_eq`,
  `Papers.arxiv_2404_08512.fourierCrossMatDoubling`,
  `Papers.arxiv_2404_08512.charpoly_fourierCrossMatDoubling`.

## Source correspondence

- `ms.tex`:
  - Section 3.1 (`\label{sec:3.1}`, `\eqref{eq:3.1}`): `skewedDoublingFun`,
    `skewedDoublingBranchMap`, `skewedDoublingEigenvalue`, `skewedDoublingTransferMat`,
    `skewedDoublingTransferOp_projN`, `skewedDoubling_edmd_exact_matrix`,
    `skewedDoubling_edmd_exact_ell2`, `charpoly_skewedDoublingTransferMat`,
    `charpoly_skewedDoubling_edmd`.
  - Section 3.2 (`\label{sec:3.2}`, `\eqref{eq:3.2}`): `blaschkeMap`, `blaschkeBranch`,
    `blaschkeMap_mapsTo_Icc`, `blaschkeBranch_mapsTo_Ioo`,
    `blaschkeMap_comp_blaschkeBranch`, `blaschkeBranch_comp_blaschkeMap`.
  - Section 3.3 (`\label{sec:3.3}`, `\eqref{eq:4.1}`): `fourierGramEntry`, `fourierCrossEntry`,
    `fourierGramEntry_eq`, `fourierCrossEntry_skewedDoubling_eq`,
    `fourierCrossEntry_doubling_eq`, `fourierCrossMatDoubling`,
    `charpoly_fourierCrossMatDoubling`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped BigOperators Matrix Polynomial Real

namespace Papers.arxiv_2404_08512

/-! ### 1. Skewed Doubling Map: Exact Transfer Matrix and Zero-Error EDMD (Section 3.1) -/

section SkewedDoublingExact

/-- The skewed doubling map `T_D : ℝ → ℝ` on `[-1, 1]` with skew parameter `a ∈ (-1, 1)`. -/
def skewedDoublingFun (a x : ℝ) : ℝ :=
  if x ≤ a then -1 + 2 * (x + 1) / (1 + a) else 1 + 2 * (x - 1) / (1 - a)

/-- Exposed `AnalyticFullBranchMap` instance for the skewed doubling map `T_D` with parameter
`a ∈ (-1, 1)` on concentric disks `1 < r < R`. -/
@[expose] def skewedDoublingBranchMap (a : ℝ) (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (r R : ℝ)
    (hr1 : 1 < r) (hrR : r < R)
    (hcontr : max (((1 + a) / 2) * R + (1 - a) / 2) (((1 - a) / 2) * R + (1 + a) / 2) ≤ r) :
    AnalyticFullBranchMap where
  d := 2
  hd := by norm_num
  T := skewedDoublingFun a
  mapsTo_Icc := fun x hx ↦ by
    have h1a : 0 < 1 + a := by linarith [ha.1]
    have h2a : 0 < 1 - a := by linarith [ha.2]
    unfold skewedDoublingFun
    by_cases hxa : x ≤ a
    · simp only [hxa, ↓reduceIte]
      have hdiv0 : 0 ≤ 2 * (x + 1) / (1 + a) := div_nonneg (by linarith [hx.1]) h1a.le
      have hdiv2 : 2 * (x + 1) / (1 + a) ≤ 2 := (div_le_iff₀ h1a).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
    · simp only [hxa, ↓reduceIte]
      push Not at hxa
      have hdiv0 : 2 * (x - 1) / (1 - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) h2a.le
      have hdiv2 : -2 ≤ 2 * (x - 1) / (1 - a) := (le_div_iff₀ h2a).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
  pts := fun j ↦ match j with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => a | ⟨2, _⟩ => 1
  pts_strictMono := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ha.1, ha.2]
  pts_zero := rfl
  pts_last := rfl
  r := r
  R := R
  hr_gt_one := hr1
  hrR := hrR
  φ := fun ℓ z ↦ match ℓ with
    | ⟨0, _⟩ => (((1 + a) / 2 : ℝ) : ℂ) * z + (((a - 1) / 2 : ℝ) : ℂ)
    | ⟨1, _⟩ => (((1 - a) / 2 : ℝ) : ℂ) * z + (((a + 1) / 2 : ℝ) : ℂ)
  φ_diff := fun ℓ ↦ by
    fin_cases ℓ <;> exact ((differentiable_id.const_mul _).add_const _).differentiableOn
  φ_mapsTo_ball := fun ℓ z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    have h1a : 0 < 1 + a := by linarith [ha.1]
    have h2a : 0 < 1 - a := by linarith [ha.2]
    fin_cases ℓ
    · dsimp only
      have hc1 : ‖(((1 + a) / 2 : ℝ) : ℂ)‖ = (1 + a) / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hc2 : ‖(((a - 1) / 2 : ℝ) : ℂ)‖ = (1 - a) / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
      calc ‖(((1 + a) / 2 : ℝ) : ℂ) * z + (((a - 1) / 2 : ℝ) : ℂ)‖
          ≤ ‖(((1 + a) / 2 : ℝ) : ℂ) * z‖ + ‖(((a - 1) / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = ((1 + a) / 2) * ‖z‖ + (1 - a) / 2 := by rw [norm_mul, hc1, hc2]
        _ < ((1 + a) / 2) * R + (1 - a) / 2 := by nlinarith
        _ ≤ r := (le_max_left _ _).trans hcontr
    · dsimp only
      have hc1 : ‖(((1 - a) / 2 : ℝ) : ℂ)‖ = (1 - a) / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hc2 : ‖(((a + 1) / 2 : ℝ) : ℂ)‖ = (1 + a) / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; ring
      calc ‖(((1 - a) / 2 : ℝ) : ℂ) * z + (((a + 1) / 2 : ℝ) : ℂ)‖
          ≤ ‖(((1 - a) / 2 : ℝ) : ℂ) * z‖ + ‖(((a + 1) / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = ((1 - a) / 2) * ‖z‖ + (1 + a) / 2 := by rw [norm_mul, hc1, hc2]
        _ < ((1 - a) / 2) * R + (1 + a) / 2 := by nlinarith
        _ ≤ r := (le_max_right _ _).trans hcontr
  φ_deriv_bdd := fun ℓ ↦ by
    fin_cases ℓ
    · refine ⟨‖(((1 + a) / 2 : ℝ) : ℂ)‖, fun z _ ↦ ?_⟩
      have hd : HasDerivAt (fun w : ℂ ↦ (((1 + a) / 2 : ℝ) : ℂ) * w + (((a - 1) / 2 : ℝ) : ℂ))
          (((1 + a) / 2 : ℝ) : ℂ) z := by
        simpa using ((hasDerivAt_id z).const_mul (((1 + a) / 2 : ℝ) : ℂ)).add_const
          (((a - 1) / 2 : ℝ) : ℂ)
      rw [hd.deriv]
    · refine ⟨‖(((1 - a) / 2 : ℝ) : ℂ)‖, fun z _ ↦ ?_⟩
      have hd : HasDerivAt (fun w : ℂ ↦ (((1 - a) / 2 : ℝ) : ℂ) * w + (((a + 1) / 2 : ℝ) : ℂ))
          (((1 - a) / 2 : ℝ) : ℂ) z := by
        simpa using ((hasDerivAt_id z).const_mul (((1 - a) / 2 : ℝ) : ℂ)).add_const
          (((a + 1) / 2 : ℝ) : ℂ)
      rw [hd.deriv]
  φReal := fun ℓ x ↦ match ℓ with
    | ⟨0, _⟩ => ((1 + a) / 2) * x + (a - 1) / 2
    | ⟨1, _⟩ => ((1 - a) / 2) * x + (a + 1) / 2
  φReal_eq := fun ℓ x _ ↦ by fin_cases ℓ <;> push_cast <;> rfl
  σ := fun _ ↦ 1
  σ_sq := fun _ ↦ Or.inl rfl
  φReal_deriv_sign := fun ℓ x _ ↦ by
    fin_cases ℓ
    · have hd : HasDerivAt (fun t : ℝ ↦ ((1 + a) / 2) * t + (a - 1) / 2) ((1 + a) / 2) x := by
        simpa using ((hasDerivAt_id x).const_mul ((1 + a) / 2)).add_const ((a - 1) / 2)
      rw [one_mul, hd.deriv]; linarith [ha.1]
    · have hd : HasDerivAt (fun t : ℝ ↦ ((1 - a) / 2) * t + (a + 1) / 2) ((1 - a) / 2) x := by
        simpa using ((hasDerivAt_id x).const_mul ((1 - a) / 2)).add_const ((a + 1) / 2)
      rw [one_mul, hd.deriv]; linarith [ha.2]
  φReal_endpoints := fun ℓ ↦ by
    fin_cases ℓ <;> exact ⟨fun _ ↦ ⟨by dsimp; ring, by dsimp; ring⟩, fun h ↦ by norm_num at h⟩
  T_comp_φReal := fun ℓ x hx ↦ by
    have h1a : 1 + a ≠ 0 := by linarith [ha.1]
    have h2a : 1 - a ≠ 0 := by linarith [ha.2]
    fin_cases ℓ
    · dsimp only [skewedDoublingFun]
      have hle : ((1 + a) / 2) * x + (a - 1) / 2 ≤ a := by nlinarith [hx.2, ha.1]
      simp only [hle, ↓reduceIte]; field_simp [h1a]; ring
    · dsimp only [skewedDoublingFun]
      have hgt : ¬(((1 - a) / 2) * x + (a + 1) / 2 ≤ a) := by push Not; nlinarith [hx.1, ha.2]
      simp only [hgt, ↓reduceIte]; field_simp [h2a]; ring
  φReal_comp_T := fun ℓ y hy ↦ by
    have h1a : 1 + a ≠ 0 := by linarith [ha.1]
    have h2a : 1 - a ≠ 0 := by linarith [ha.2]
    fin_cases ℓ
    · dsimp only [skewedDoublingFun] at hy ⊢
      have hle : y ≤ a := hy.2.le
      simp only [hle, ↓reduceIte]; field_simp [h1a]; ring
    · dsimp only [skewedDoublingFun] at hy ⊢
      have hgt : ¬(y ≤ a) := not_le.mpr hy.1
      simp only [hgt, ↓reduceIte]; field_simp [h2a]; ring
  T_at_zero := by simp [skewedDoublingFun, ha.1.le]
  T_at_last := by simp [skewedDoublingFun, not_le.mpr ha.2]
  T_at_interior := fun j hj0 hjd ↦ by
    rcases j with ⟨k, hk⟩
    dsimp only at hj0 hjd
    have hk1 : k = 1 := by omega
    subst hk1
    left
    have h1a : 1 + a ≠ 0 := by linarith [ha.1]
    dsimp only [skewedDoublingFun]
    simp only [le_refl, ↓reduceIte]
    field_simp [h1a]; ring

/-- The `n`-th exact eigenvalue `λ_n = ((1 + a) / 2)^{n + 1} + ((1 - a) / 2)^{n + 1}` of the
transfer operator for the skewed doubling map with skew `a`. -/
def skewedDoublingEigenvalue (a : ℝ) (n : ℕ) : ℂ :=
  (((1 + a) / 2 : ℝ) : ℂ) ^ (n + 1) + (((1 - a) / 2 : ℝ) : ℂ) ^ (n + 1)

/-- The `(k, ℓ)` entry of the transfer operator matrix `L` of the skewed doubling map in the
orthonormal basis `e_n(z) = (z / ρ)^n` of `HardyDisk ρ`. -/
def skewedDoublingTransferEntry (a ρ : ℝ) (k ℓ : ℕ) : ℂ :=
  if k ≤ ℓ then
    ((ℓ.choose k : ℂ) * (ρ : ℂ) ^ k / (ρ : ℂ) ^ ℓ) *
      ((((1 + a) / 2 : ℝ) : ℂ) ^ (k + 1) * (((a - 1) / 2 : ℝ) : ℂ) ^ (ℓ - k) +
        (((1 - a) / 2 : ℝ) : ℂ) ^ (k + 1) * (((a + 1) / 2 : ℝ) : ℂ) ^ (ℓ - k))
  else 0

/-- The `N × N` finite-section transfer matrix `L_N` for the skewed doubling map in the
orthonormal basis `e_n(z) = (z / ρ)^n`. -/
def skewedDoublingTransferMat (a ρ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k ℓ ↦ skewedDoublingTransferEntry a ρ k.val ℓ.val

/-- The `N × N` diagonal scaling matrix `V_N = diag(ρ^0, ..., ρ^{N - 1})`. -/
def skewedDoublingScaleMat (ρ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k : Fin N ↦ (ρ : ℂ) ^ k.val

/-- The `N × N` inverse diagonal scaling matrix `V_N⁻¹ = diag(ρ^0, ..., ρ^{-(N - 1)})`. -/
def skewedDoublingScaleMatInv (ρ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k : Fin N ↦ ((ρ : ℂ) ^ k.val)⁻¹

/-- Subdiagonal entries of `skewedDoublingTransferMat a ρ N` vanish (`L_N` is upper triangular). -/
theorem skewedDoublingTransferMat_of_gt (a ρ : ℝ) (N : ℕ) {k ℓ : Fin N} (h : ℓ < k) :
    skewedDoublingTransferMat a ρ N k ℓ = 0 := by
  have hnot : ¬ (k.val ≤ ℓ.val) := not_le.mpr h
  simp only [skewedDoublingTransferMat, Matrix.of_apply, skewedDoublingTransferEntry, hnot,
    ↓reduceIte]

/-- `skewedDoublingTransferMat a ρ N` is upper triangular. -/
theorem isUpperTriangular_skewedDoublingTransferMat (a ρ : ℝ) (N : ℕ) :
    (skewedDoublingTransferMat a ρ N).IsUpperTriangular :=
  fun _ _ h ↦ skewedDoublingTransferMat_of_gt a ρ N h

/-- Diagonal entries of `skewedDoublingTransferMat a ρ N` equal the exact eigenvalues
`λ_k = ((1 + a) / 2)^{k + 1} + ((1 - a) / 2)^{k + 1}` whenever `ρ ≠ 0`. -/
theorem skewedDoublingTransferMat_diag (a : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (N : ℕ) (k : Fin N) :
    skewedDoublingTransferMat a ρ N k k = skewedDoublingEigenvalue a k.val := by
  have hρc : (ρ : ℂ) ^ k.val ≠ 0 := pow_ne_zero k.val (Complex.ofReal_ne_zero.mpr hρ)
  simp only [skewedDoublingTransferMat, Matrix.of_apply, skewedDoublingTransferEntry, le_refl,
    ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
    div_self hρc, skewedDoublingEigenvalue]

private lemma ell2_sum_apply {ι : Type*} (s : Finset ι) (g : ι → Ell2) (k : ℕ) :
    (∑ i ∈ s, g i) k = ∑ i ∈ s, g i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private lemma skewedDoublingBranchMap_deriv_φ (a : ℝ) (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (r R : ℝ)
    (hr1 : 1 < r) (hrR : r < R)
    (hcontr : max (((1 + a) / 2) * R + (1 - a) / 2) (((1 - a) / 2) * R + (1 + a) / 2) ≤ r)
    (z : ℂ) :
    deriv ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ (0 : Fin 2)) z =
      (((1 + a) / 2 : ℝ) : ℂ) ∧
    deriv ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ (1 : Fin 2)) z =
      (((1 - a) / 2 : ℝ) : ℂ) := by
  constructor
  · have hd : HasDerivAt (fun w : ℂ ↦ (((1 + a) / 2 : ℝ) : ℂ) * w + (((a - 1) / 2 : ℝ) : ℂ))
        (((1 + a) / 2 : ℝ) : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (((1 + a) / 2 : ℝ) : ℂ)).add_const
        (((a - 1) / 2 : ℝ) : ℂ)
    exact hd.deriv
  · have hd : HasDerivAt (fun w : ℂ ↦ (((1 - a) / 2 : ℝ) : ℂ) * w + (((a + 1) / 2 : ℝ) : ℂ))
        (((1 - a) / 2 : ℝ) : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (((1 - a) / 2 : ℝ) : ℂ)).add_const
        (((a + 1) / 2 : ℝ) : ℂ)
    exact hd.deriv

/-- Pointwise polynomial identity for the transfer operator of the skewed doubling map applied to
a monomial `z ↦ z^ℓ`. -/
theorem skewedDoubling_transfer_monomial_identity (a : ℝ) (ℓ : ℕ) (z : ℂ) :
    (((1 + a) / 2 : ℝ) : ℂ) *
        ((((1 + a) / 2 : ℝ) : ℂ) * z + (((a - 1) / 2 : ℝ) : ℂ)) ^ ℓ +
      (((1 - a) / 2 : ℝ) : ℂ) *
        ((((1 - a) / 2 : ℝ) : ℂ) * z + (((a + 1) / 2 : ℝ) : ℂ)) ^ ℓ =
    ∑ k ∈ Finset.range (ℓ + 1),
      ((ℓ.choose k : ℂ) *
        ((((1 + a) / 2 : ℝ) : ℂ) ^ (k + 1) * (((a - 1) / 2 : ℝ) : ℂ) ^ (ℓ - k) +
          (((1 - a) / 2 : ℝ) : ℂ) ^ (k + 1) * (((a + 1) / 2 : ℝ) : ℂ) ^ (ℓ - k))) * z ^ k := by
  rw [add_pow, add_pow, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, mul_pow, pow_succ, pow_succ]
  ring

/-- Action of the transfer operator of `skewedDoublingBranchMap` on the `ℓ`-th orthonormal
monomial basis vector `e_ℓ(z) = (z / ρ)^ℓ`: the image lies in `span {e_0, ..., e_ℓ}` with exact
matrix coefficients `skewedDoublingTransferEntry a ρ k ℓ`. -/
theorem transferOpH2_skewedDoubling_basis (a : ℝ) (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (r R : ℝ)
    (hr1 : 1 < r) (hrR : r < R)
    (hcontr : max (((1 + a) / 2) * R + (1 - a) / 2) (((1 - a) / 2) * R + (1 + a) / 2) ≤ r)
    {ρ : ℝ} (hρr : r < ρ) (hρR : ρ < R) (ℓ : ℕ) :
    transferOpH2 (skewedDoublingBranchMap a ha r R hr1 hrR hcontr) hρr hρR (hardyDiskBasis ρ ℓ) =
      ∑ k ∈ Finset.range (ℓ + 1),
        skewedDoublingTransferEntry a ρ k ℓ • hardyDiskBasis ρ k := by
  have hρpos : 0 < ρ := by linarith
  have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρpos.ne'
  have hρpow : (ρ : ℂ) ^ ℓ ≠ 0 := pow_ne_zero ℓ hρne
  apply HardyDisk.ext_on_ball hρpos
  intro z hz
  have hzR : z ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball hρR.le hz
  rw [transferOpH2_apply (skewedDoublingBranchMap a ha r R hr1 hrR hcontr) hρr hρR
    (hardyDiskBasis ρ ℓ) hz, HardyDisk.sum_apply _ _ hz]
  change ∑ b : Fin 2,
      ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).σ b : ℂ) *
        deriv ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ b) z *
        (hardyDiskBasis ρ ℓ) ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ b z) = _
  rw [Fin.sum_univ_two]
  have hφ0_ball :
      (skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ (0 : Fin 2) z ∈ Metric.ball (0 : ℂ) ρ :=
    Metric.ball_subset_ball hρr.le
      ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ_mapsTo_ball (0 : Fin 2) hzR)
  have hφ1_ball :
      (skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ (1 : Fin 2) z ∈ Metric.ball (0 : ℂ) ρ :=
    Metric.ball_subset_ball hρr.le
      ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ_mapsTo_ball (1 : Fin 2) hzR)
  obtain ⟨hd0, hd1⟩ := skewedDoublingBranchMap_deriv_φ a ha r R hr1 hrR hcontr z
  have hσ0 : ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).σ (0 : Fin 2) : ℂ) = 1 := by
    simp [skewedDoublingBranchMap]
  have hσ1 : ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).σ (1 : Fin 2) : ℂ) = 1 := by
    simp [skewedDoublingBranchMap]
  have hφ0_val : (skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ (0 : Fin 2) z =
      (((1 + a) / 2 : ℝ) : ℂ) * z + (((a - 1) / 2 : ℝ) : ℂ) := rfl
  have hφ1_val : (skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ (1 : Fin 2) z =
      (((1 - a) / 2 : ℝ) : ℂ) * z + (((a + 1) / 2 : ℝ) : ℂ) := rfl
  rw [hardyDiskBasis_apply ℓ hφ0_ball, hardyDiskBasis_apply ℓ hφ1_ball,
    hσ0, hσ1, one_mul, one_mul, hd0, hd1, hφ0_val, hφ1_val, div_pow, div_pow]
  have hpull :
      (((1 + a) / 2 : ℝ) : ℂ) *
          (((((1 + a) / 2 : ℝ) : ℂ) * z + (((a - 1) / 2 : ℝ) : ℂ)) ^ ℓ / (ρ : ℂ) ^ ℓ) +
        (((1 - a) / 2 : ℝ) : ℂ) *
          (((((1 - a) / 2 : ℝ) : ℂ) * z + (((a + 1) / 2 : ℝ) : ℂ)) ^ ℓ / (ρ : ℂ) ^ ℓ) =
      ((((1 + a) / 2 : ℝ) : ℂ) *
          ((((1 + a) / 2 : ℝ) : ℂ) * z + (((a - 1) / 2 : ℝ) : ℂ)) ^ ℓ +
        (((1 - a) / 2 : ℝ) : ℂ) *
          ((((1 - a) / 2 : ℝ) : ℂ) * z + (((a + 1) / 2 : ℝ) : ℂ)) ^ ℓ) / (ρ : ℂ) ^ ℓ := by
    ring
  rw [hpull, skewedDoubling_transfer_monomial_identity a ℓ z, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [HardyDisk.smul_apply, hardyDiskBasis_apply k hz, skewedDoublingTransferEntry,
    ite_eq_left hkle, div_pow]
  have hρk : (ρ : ℂ) ^ k ≠ 0 := pow_ne_zero k hρne
  field_simp [hρk, hρpow]

private lemma hardyDiskRepr_basis_apply (ρ : ℝ) (m k : ℕ) :
    hardyDiskRepr ρ (hardyDiskBasis ρ m) k = if m = k then 1 else 0 := by
  have hrep : hardyDiskRepr ρ (hardyDiskBasis ρ m) k =
      inner ℂ (hardyDiskBasis ρ k) (hardyDiskBasis ρ m) := by
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have h1 := hardyDiskRepr_eq_fourierCoeff 0 (hardyDiskBasis 0 m) k
      have h2 : inner ℂ (hardyDiskBasis 0 k) (hardyDiskBasis 0 m) =
          fourierCoeff
            ((hardyDiskBasis 0 m).toUnit : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) k := by
        rw [HardyDisk.inner_eq_toUnit, toUnit_hardyDiskBasis, toUnit_hardyDiskBasis,
          ← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr]
      rw [h1, h2]
    · rw [hardyDiskRepr_apply hρ0, inner_hardyDiskBasis hρ0]
  rw [hrep, orthonormal_iff_ite.mp (hardyDiskBasis ρ).orthonormal k m]
  by_cases hmk : m = k
  · subst hmk; simp
  · have hkm : k ≠ m := Ne.symm hmk
    simp [hmk, hkm]

/-- Coordinate matrix entries `(L e_ℓ, e_k)` of `transferOpH2` for the skewed doubling map match
`skewedDoublingTransferEntry a ρ k ℓ`. -/
theorem hardyDiskRepr_transferOpH2_skewedDoubling_basis (a : ℝ) (ha : a ∈ Set.Ioo (-1 : ℝ) 1)
    (r R : ℝ) (hr1 : 1 < r) (hrR : r < R)
    (hcontr : max (((1 + a) / 2) * R + (1 - a) / 2) (((1 - a) / 2) * R + (1 + a) / 2) ≤ r)
    {ρ : ℝ} (hρr : r < ρ) (hρR : ρ < R) (k ℓ : ℕ) :
    hardyDiskRepr ρ
        (transferOpH2 (skewedDoublingBranchMap a ha r R hr1 hrR hcontr) hρr hρR
          (hardyDiskBasis ρ ℓ)) k =
      skewedDoublingTransferEntry a ρ k ℓ := by
  rw [transferOpH2_skewedDoubling_basis a ha r R hr1 hrR hcontr hρr hρR ℓ, map_sum,
    ell2_sum_apply]
  have hterm : ∀ m ∈ Finset.range (ℓ + 1),
      hardyDiskRepr ρ (skewedDoublingTransferEntry a ρ m ℓ • hardyDiskBasis ρ m) k =
        if m = k then skewedDoublingTransferEntry a ρ m ℓ else 0 := fun m _ ↦ by
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hardyDiskRepr_basis_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  by_cases hkl : k ≤ ℓ
  · simp [hkl]
  · simp [skewedDoublingTransferEntry, hkl]

/-- Exact finite-rank invariance on `HardyDisk ρ`: for the skewed doubling map,
`(1 - P_N) ∘ L ∘ P_N = 0`, equivalently `P_N ∘ L ∘ P_N = L ∘ P_N`. -/
theorem taylorProj_comp_transferOpH2_skewedDoubling_comp_taylorProj
    (a : ℝ) (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (r R : ℝ) (hr1 : 1 < r) (hrR : r < R)
    (hcontr : max (((1 + a) / 2) * R + (1 - a) / 2) (((1 - a) / 2) * R + (1 + a) / 2) ≤ r)
    {ρ : ℝ} (hρr : r < ρ) (hρR : ρ < R) (N : ℕ) :
    ((taylorProj ρ N).comp
        (transferOpH2 (skewedDoublingBranchMap a ha r R hr1 hrR hcontr) hρr hρR)).comp
        (taylorProj ρ N) =
      (transferOpH2 (skewedDoublingBranchMap a ha r R hr1 hrR hcontr) hρr hρR).comp
        (taylorProj ρ N) := by
  let L := transferOpH2 (skewedDoublingBranchMap a ha r R hr1 hrR hcontr) hρr hρR
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply (hardyDiskRepr ρ).injective
  apply lp.ext
  funext k
  change hardyDiskRepr ρ (taylorProj ρ N (L (taylorProj ρ N f))) k =
    hardyDiskRepr ρ (L (taylorProj ρ N f)) k
  rw [hardyDiskRepr_taylorProj]
  split_ifs with hk
  · rfl
  · symm
    rw [taylorProj_apply, map_sum, map_sum, ell2_sum_apply]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have hkn : ¬ (k ≤ n) := by
      have hn' : n < N := Finset.mem_range.mp hn
      omega
    rw [hardyDiskRepr_transferOpH2_skewedDoubling_basis a ha r R hr1 hrR hcontr hρr hρR k n,
      skewedDoublingTransferEntry, ite_eq_right hkn, mul_zero]

/-- The `Ell2` operator representation of the skewed doubling transfer operator in the orthonormal
basis `(hardyDiskBasis ρ)`. -/
def skewedDoublingTransferOp (a : ℝ) (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (r R : ℝ)
    (hr1 : 1 < r) (hrR : r < R)
    (hcontr : max (((1 + a) / 2) * R + (1 - a) / 2) (((1 - a) / 2) * R + (1 + a) / 2) ≤ r)
    {ρ : ℝ} (hρr : r < ρ) (hρR : ρ < R) : Ell2 →L[ℂ] Ell2 :=
  ((hardyDiskRepr ρ).toLinearIsometry.toContinuousLinearMap.comp
    (transferOpH2 (skewedDoublingBranchMap a ha r R hr1 hrR hcontr) hρr hρR)).comp
    (hardyDiskRepr ρ).symm.toLinearIsometry.toContinuousLinearMap

private lemma projN_eq_conj_taylorProj (ρ : ℝ) (N : ℕ) :
    projN N =
      ((hardyDiskRepr ρ).toLinearIsometry.toContinuousLinearMap.comp (taylorProj ρ N)).comp
        (hardyDiskRepr ρ).symm.toLinearIsometry.toContinuousLinearMap := by
  ext x k
  change projN N x k = hardyDiskRepr ρ (taylorProj ρ N ((hardyDiskRepr ρ).symm x)) k
  rw [projN_apply, hardyDiskRepr_taylorProj, (hardyDiskRepr ρ).apply_symm_apply x]

/-- Exact finite-rank invariance on `Ell2`: `(1 - P_N) ∘ L ∘ P_N = 0` for the skewed doubling
map. -/
theorem skewedDoublingTransferOp_projN (a : ℝ) (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (r R : ℝ)
    (hr1 : 1 < r) (hrR : r < R)
    (hcontr : max (((1 + a) / 2) * R + (1 - a) / 2) (((1 - a) / 2) * R + (1 + a) / 2) ≤ r)
    {ρ : ℝ} (hρr : r < ρ) (hρR : ρ < R) (N : ℕ) :
    (((1 : Ell2 →L[ℂ] Ell2) - projN N).comp
      (skewedDoublingTransferOp a ha r R hr1 hrR hcontr hρr hρR)).comp (projN N) = 0 := by
  let L := skewedDoublingTransferOp a ha r R hr1 hrR hcontr hρr hρR
  have hprojL : ((projN N).comp L).comp (projN N) = L.comp (projN N) := by
    ext x k
    change (projN N (L (projN N x))) k = (L (projN N x)) k
    rw [projN_eq_conj_taylorProj ρ N]
    have hLapp : ∀ y : Ell2, L y =
        hardyDiskRepr ρ (transferOpH2 (skewedDoublingBranchMap a ha r R hr1 hrR hcontr) hρr hρR
          ((hardyDiskRepr ρ).symm y)) := fun _ ↦ rfl
    change hardyDiskRepr ρ (taylorProj ρ N ((hardyDiskRepr ρ).symm
      (L (hardyDiskRepr ρ (taylorProj ρ N ((hardyDiskRepr ρ).symm x)))))) k =
      (L (hardyDiskRepr ρ (taylorProj ρ N ((hardyDiskRepr ρ).symm x)))) k
    rw [hLapp, (hardyDiskRepr ρ).symm_apply_apply, (hardyDiskRepr ρ).symm_apply_apply]
    have hEq := congrArg (fun T : HardyDisk ρ →L[ℂ] HardyDisk ρ ↦
        hardyDiskRepr ρ (T ((hardyDiskRepr ρ).symm x)) k)
      (taylorProj_comp_transferOpH2_skewedDoubling_comp_taylorProj
        a ha r R hr1 hrR hcontr hρr hρR N)
    simpa [ContinuousLinearMap.comp_apply] using hEq
  ext x k
  change (L (projN N x) - projN N (L (projN N x))) k = 0
  have hEq := congrArg (fun T : Ell2 →L[ℂ] Ell2 ↦ T x) hprojL
  simp only [ContinuousLinearMap.comp_apply] at hEq
  rw [hEq, sub_self]
  rfl

/-- The finite-section operator `P_N L P_N` on `Ell2` for the skewed doubling map is the lifting
of `skewedDoublingTransferMat a ρ N`. -/
theorem projN_comp_skewedDoublingTransferOp_comp_projN
    (a : ℝ) (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (r R : ℝ) (hr1 : 1 < r) (hrR : r < R)
    (hcontr : max (((1 + a) / 2) * R + (1 - a) / 2) (((1 - a) / 2) * R + (1 + a) / 2) ≤ r)
    {ρ : ℝ} (hρr : r < ρ) (hρR : ρ < R) (N : ℕ) :
    ((projN N).comp (skewedDoublingTransferOp a ha r R hr1 hrR hcontr hρr hρR)).comp (projN N) =
      liftMatrix N (skewedDoublingTransferMat a ρ N) := by
  have hsingle : ∀ m : ℕ,
      (((projN N).comp (skewedDoublingTransferOp a ha r R hr1 hrR hcontr hρr hρR)).comp (projN N))
        (lp.single 2 m (1 : ℂ)) =
      liftMatrix N (skewedDoublingTransferMat a ρ N) (lp.single 2 m (1 : ℂ)) := by
    intro m
    ext k
    rw [liftMatrix_apply_single]
    change projN N (skewedDoublingTransferOp a ha r R hr1 hrR hcontr hρr hρR
      (projN N (lp.single 2 m (1 : ℂ)))) k = _
    rw [projN_apply]
    by_cases hk : k < N
    · rw [ite_eq_left hk, dite_eq_left hk]
      by_cases hm : m < N
      · rw [dite_eq_left hm]
        have hpm : projN N (lp.single 2 m (1 : ℂ)) = lp.single 2 m (1 : ℂ) := by
          ext j; rw [projN_apply, lp.single_apply]
          by_cases hjm : j = m
          · subst hjm; simp [hm]
          · simp [Pi.single_eq_of_ne hjm]
        rw [hpm]
        have hsymm : (hardyDiskRepr ρ).symm (lp.single 2 m (1 : ℂ)) = hardyDiskBasis ρ m := by
          apply (hardyDiskRepr ρ).injective
          rw [(hardyDiskRepr ρ).apply_symm_apply]
          ext j
          rw [hardyDiskRepr_basis_apply, lp.single_apply]
          by_cases hmj : m = j
          · subst hmj; simp
          · simp [hmj]
        change hardyDiskRepr ρ
          (transferOpH2 (skewedDoublingBranchMap a ha r R hr1 hrR hcontr) hρr hρR
            ((hardyDiskRepr ρ).symm (lp.single 2 m (1 : ℂ)))) k = _
        rw [hsymm, hardyDiskRepr_transferOpH2_skewedDoubling_basis a ha r R hr1 hrR hcontr hρr hρR]
        rfl
      · rw [dite_eq_right hm]
        have hpm : projN N (lp.single 2 m (1 : ℂ)) = 0 := by
          ext j; rw [projN_apply, lp.single_apply]
          by_cases hj : j < N
          · have hne : j ≠ m := fun h ↦ hm (h ▸ hj)
            simp [hj, Pi.single_eq_of_ne hne]
          · simp [hj]
        rw [hpm, map_zero]
        rfl
    · rw [ite_eq_right hk, dite_eq_right hk]
  ext x k
  have hpx : projN N x = ∑ j : Fin N, x j.val • lp.single 2 j.val (1 : ℂ) := by
    ext m
    rw [projN_apply, ell2_sum_apply]
    have hterm : ∀ j : Fin N,
        (x j.val • lp.single 2 j.val (1 : ℂ) : Ell2) m = if j.val = m then x j.val else 0 := by
      intro j
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
      by_cases hjm : j.val = m
      · subst hjm; simp
      · simp [hjm]
    simp_rw [hterm]
    by_cases hm : m < N
    · rw [ite_eq_left hm, Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro j _ hjm; simp [show j.val ≠ m from fun h ↦ hjm (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hm]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [show j.val ≠ m from fun h ↦ hm (h ▸ j.isLt)]
  have hL :
      (((projN N).comp (skewedDoublingTransferOp a ha r R hr1 hrR hcontr hρr hρR)).comp (projN N))
        x =
      (((projN N).comp (skewedDoublingTransferOp a ha r R hr1 hrR hcontr hρr hρR)).comp (projN N))
        (projN N x) := by
    change projN N (skewedDoublingTransferOp a ha r R hr1 hrR hcontr hρr hρR (projN N x)) =
      projN N (skewedDoublingTransferOp a ha r R hr1 hrR hcontr hρr hρR (projN N (projN N x)))
    have hid := congrArg (fun T : Ell2 →L[ℂ] Ell2 ↦ T x) (projN_comp_projN N)
    simp only [ContinuousLinearMap.comp_apply] at hid
    rw [hid]
  have hR :
      liftMatrix N (skewedDoublingTransferMat a ρ N) x =
      liftMatrix N (skewedDoublingTransferMat a ρ N) (projN N x) := by
    have hid := congrArg (fun T : Ell2 →L[ℂ] Ell2 ↦ T x)
      (liftMatrix_comp_projN N (skewedDoublingTransferMat a ρ N))
    simp only [ContinuousLinearMap.comp_apply] at hid
    exact hid.symm
  rw [hL, hR, hpx, map_sum, map_sum, ell2_sum_apply, ell2_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, hsingle j.val]

/-- Exact matrix factorization `\hat G_N = \hat H_N V_N⁻¹ L_N V_N` for the skewed doubling map,
holding with zero remainder because `(1 - P_N) L P_N = 0`. -/
theorem edmdGMat_skewedDoubling_eq {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) {ρ : ℝ} (hρ : ρ ≠ 0)
    (N : ℕ) :
    edmdGMat (skewedDoublingFun a) N =
      gramMat N * skewedDoublingScaleMatInv ρ N *
        skewedDoublingTransferMat a ρ N * skewedDoublingScaleMat ρ N := by
  have h1a : 0 < 1 + a := by linarith [ha.1]
  have h2a : 0 < 1 - a := by linarith [ha.2]
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  let R : ℝ := 4 / (1 - |a|)
  have h1abs : 0 < 1 - |a| := by linarith [abs_lt.mpr ha]
  have hcontr_lt : max (((1 + a) / 2) * R + (1 - a) / 2) (((1 - a) / 2) * R + (1 + a) / 2) < R := by
    have hR1 : 1 < R := by
      rw [show (1 : ℝ) = (1 - |a|) / (1 - |a|) by field_simp [h1abs.ne']]
      exact div_lt_div_of_pos_right (by linarith [abs_nonneg a]) h1abs
    apply max_lt <;> nlinarith
  let r : ℝ := max (3 / 2)
    (max (((1 + a) / 2) * R + (1 - a) / 2) (((1 - a) / 2) * R + (1 + a) / 2))
  have hr1 : 1 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR_gt : 3 / 2 < R := by
    rw [lt_div_iff₀ h1abs]; linarith [abs_nonneg a]
  have hrR : r < R := max_lt hR_gt hcontr_lt
  have hcontr : max (((1 + a) / 2) * R + (1 - a) / 2) (((1 - a) / 2) * R + (1 + a) / 2) ≤ r :=
    le_max_right _ _
  ext k ℓ
  rw [edmdGMat_apply, edmdGInf_def]
  have hcast :
      (((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1,
          (skewedDoublingFun a x) ^ k.val * x ^ ℓ.val : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1,
        (((skewedDoublingFun a x : ℂ) ^ k.val) * ((x : ℂ) ^ ℓ.val)) := by
    push_cast
    rw [← intervalIntegral.integral_ofReal]
    congr 1
    exact intervalIntegral.integral_congr fun x _ ↦ by push_cast; rfl
  rw [hcast]
  have hgi (b : Fin (skewedDoublingBranchMap a ha r R hr1 hrR hcontr).d) :
      IntegrableOn (fun x : ℝ ↦
        ((x : ℂ) ^ k.val) *
          (((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).σ b : ℂ) *
            deriv ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ b) (x : ℂ) *
            (((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φReal b x : ℂ) ^ ℓ.val)))
        (Set.Ioo (-1) 1) := by
    have hcont : ContinuousOn (fun x : ℝ ↦
        ((x : ℂ) ^ k.val) *
          (((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).σ b : ℂ) *
            deriv ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ b) (x : ℂ) *
            (((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φReal b x : ℂ) ^ ℓ.val)))
        (Set.Icc (-1) 1) := by
      have h1 : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ k.val) (Set.Icc (-1) 1) := by fun_prop
      have h2 : ContinuousOn (fun x : ℝ ↦
          ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).σ b : ℂ) *
            deriv ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ b) (x : ℂ))
          (Set.Icc (-1) 1) :=
        (((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ_deriv_diff b).continuousOn.comp
          Complex.continuous_ofReal.continuousOn fun _ hx ↦
            (skewedDoublingBranchMap a ha r R hr1 hrR hcontr).ofReal_mem_ball_R hx).const_mul _
      have h3 : ContinuousOn (fun x : ℝ ↦
          ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φReal b x : ℂ) ^ ℓ.val)
          (Set.Icc (-1) 1) :=
        (Complex.continuous_ofReal.comp_continuousOn
          ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φReal_continuousOn b)).pow ℓ.val
      exact h1.mul (h2.mul h3)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hdual := integral_comp_mul_eq_integral_mul_transferOp
    (skewedDoublingBranchMap a ha r R hr1 hrR hcontr)
    (fun x : ℝ ↦ (x : ℂ) ^ k.val) (fun x : ℝ ↦ (x : ℂ) ^ ℓ.val) hgi
  change (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1,
      ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).T x : ℂ) ^ k.val * (x : ℂ) ^ ℓ.val = _
  rw [hdual]
  have hintegrand : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ((x : ℂ) ^ k.val) *
        (∑ b : Fin (skewedDoublingBranchMap a ha r R hr1 hrR hcontr).d,
          ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).σ b : ℂ) *
            deriv ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ b) (x : ℂ) *
            ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φReal b x : ℂ) ^ ℓ.val) =
      ∑ m ∈ Finset.range (ℓ.val + 1),
        ((ℓ.val.choose m : ℂ) *
          ((((1 + a) / 2 : ℝ) : ℂ) ^ (m + 1) * (((a - 1) / 2 : ℝ) : ℂ) ^ (ℓ.val - m) +
            (((1 - a) / 2 : ℝ) : ℂ) ^ (m + 1) * (((a + 1) / 2 : ℝ) : ℂ) ^ (ℓ.val - m))) *
          ((x : ℂ) ^ k.val * (x : ℂ) ^ m) := fun x _ ↦ by
    have hsum2 :
        ∑ b : Fin 2,
          ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).σ b : ℂ) *
            deriv ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ b) (x : ℂ) *
            ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φReal b x : ℂ) ^ ℓ.val =
        (((1 + a) / 2 : ℝ) : ℂ) *
            ((((1 + a) / 2 : ℝ) : ℂ) * (x : ℂ) + (((a - 1) / 2 : ℝ) : ℂ)) ^ ℓ.val +
          (((1 - a) / 2 : ℝ) : ℂ) *
            ((((1 - a) / 2 : ℝ) : ℂ) * (x : ℂ) + (((a + 1) / 2 : ℝ) : ℂ)) ^ ℓ.val := by
      rw [Fin.sum_univ_two]
      obtain ⟨hd0, hd1⟩ := skewedDoublingBranchMap_deriv_φ a ha r R hr1 hrR hcontr (x : ℂ)
      have hσ0 : ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).σ (0 : Fin 2) : ℂ) = 1 := by
        simp [skewedDoublingBranchMap]
      have hσ1 : ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).σ (1 : Fin 2) : ℂ) = 1 := by
        simp [skewedDoublingBranchMap]
      have hφ0 : ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φReal (0 : Fin 2) x : ℂ) =
          (((1 + a) / 2 : ℝ) : ℂ) * (x : ℂ) + (((a - 1) / 2 : ℝ) : ℂ) := by
        change ((((1 + a) / 2) * x + (a - 1) / 2 : ℝ) : ℂ) = _; push_cast; rfl
      have hφ1 : ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φReal (1 : Fin 2) x : ℂ) =
          (((1 - a) / 2 : ℝ) : ℂ) * (x : ℂ) + (((a + 1) / 2 : ℝ) : ℂ) := by
        change ((((1 - a) / 2) * x + (a + 1) / 2 : ℝ) : ℂ) = _; push_cast; rfl
      rw [hσ0, hσ1, one_mul, one_mul, hd0, hd1, hφ0, hφ1]
    change (x : ℂ) ^ k.val * (∑ b : Fin 2, _) = _
    rw [hsum2, skewedDoubling_transfer_monomial_identity a ℓ.val (x : ℂ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hint_eq :
      ∫ x in (-1 : ℝ)..1,
          ((x : ℂ) ^ k.val) *
            (∑ b : Fin (skewedDoublingBranchMap a ha r R hr1 hrR hcontr).d,
              ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).σ b : ℂ) *
                deriv ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φ b) (x : ℂ) *
                ((skewedDoublingBranchMap a ha r R hr1 hrR hcontr).φReal b x : ℂ) ^ ℓ.val) =
      ∫ x in (-1 : ℝ)..1,
        ∑ m ∈ Finset.range (ℓ.val + 1),
          ((ℓ.val.choose m : ℂ) *
            ((((1 + a) / 2 : ℝ) : ℂ) ^ (m + 1) * (((a - 1) / 2 : ℝ) : ℂ) ^ (ℓ.val - m) +
              (((1 - a) / 2 : ℝ) : ℂ) ^ (m + 1) * (((a + 1) / 2 : ℝ) : ℂ) ^ (ℓ.val - m))) *
            ((x : ℂ) ^ k.val * (x : ℂ) ^ m) :=
    intervalIntegral.integral_congr fun x hx ↦
      hintegrand x (by rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx)
  rw [hint_eq, intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · have hrhs :
        (gramMat N * skewedDoublingScaleMatInv ρ N *
            skewedDoublingTransferMat a ρ N * skewedDoublingScaleMat ρ N) k ℓ =
        ∑ m : Fin N,
          gramMat N k m * ((ρ : ℂ) ^ m.val)⁻¹ *
            skewedDoublingTransferEntry a ρ m.val ℓ.val * (ρ : ℂ) ^ ℓ.val := by
      simp only [Matrix.mul_apply, skewedDoublingScaleMat, skewedDoublingScaleMatInv,
        Matrix.diagonal_apply, skewedDoublingTransferMat, Matrix.of_apply]
      have h1 : ∀ j : Fin N,
          (∑ x : Fin N, (∑ y : Fin N,
            gramMat N k y * if y = x then ((ρ : ℂ) ^ y.val)⁻¹ else 0) *
              skewedDoublingTransferEntry a ρ x.val j.val) *
            (if j = ℓ then (ρ : ℂ) ^ j.val else 0) =
          if j = ℓ then
            (∑ x : Fin N, gramMat N k x * ((ρ : ℂ) ^ x.val)⁻¹ *
              skewedDoublingTransferEntry a ρ x.val ℓ.val) * (ρ : ℂ) ^ ℓ.val
          else 0 := fun j ↦ by
        split_ifs with hj
        · subst hj
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 1
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hyx; simp [hyx]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp
      simp_rw [h1]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    rw [hrhs]
    have hfin_range :
        ∑ m : Fin N,
            gramMat N k m * ((ρ : ℂ) ^ m.val)⁻¹ *
              skewedDoublingTransferEntry a ρ m.val ℓ.val * (ρ : ℂ) ^ ℓ.val =
        ∑ m ∈ Finset.range N,
          if hm : m < N then
            gramMat N k ⟨m, hm⟩ * ((ρ : ℂ) ^ m)⁻¹ *
              skewedDoublingTransferEntry a ρ m ℓ.val * (ρ : ℂ) ^ ℓ.val
          else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dite_eq_left m.isLt]
    rw [hfin_range]
    have hsubset : Finset.range (ℓ.val + 1) ⊆ Finset.range N :=
      Finset.range_mono (Nat.succ_le_of_lt ℓ.isLt)
    symm
    rw [← Finset.sum_subset hsubset]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmle : m ≤ ℓ.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hmN : m < N := lt_of_le_of_lt hmle ℓ.isLt
      rw [dite_eq_left hmN, gramMat_eq_integral N k ⟨m, hmN⟩, skewedDoublingTransferEntry,
        ite_eq_left hmle, intervalIntegral.integral_const_mul]
      have hint_cast :
          (((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, x ^ k.val * x ^ m : ℝ) : ℂ) =
          (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1, ((x : ℂ) ^ k.val * (x : ℂ) ^ m) := by
        push_cast
        rw [← intervalIntegral.integral_ofReal]
        congr 1
        exact intervalIntegral.integral_congr fun x _ ↦ by push_cast; rfl
      rw [hint_cast]
      have hρm : (ρ : ℂ) ^ m ≠ 0 := pow_ne_zero m hρc
      have hρℓ : (ρ : ℂ) ^ ℓ.val ≠ 0 := pow_ne_zero ℓ.val hρc
      field_simp [hρm, hρℓ]
    · intro m hmN hmnot
      have hmN' : m < N := Finset.mem_range.mp hmN
      have hnotle : ¬ (m ≤ ℓ.val) := by rw [Finset.mem_range] at hmnot; omega
      rw [dite_eq_left hmN', skewedDoublingTransferEntry, ite_eq_right hnotle]
      simp
  · intro m _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Exactness of infinite-node monomial EDMD for the skewed doubling map (matrix form):
`V_N \hat H_N⁻¹ \hat G_N V_N⁻¹ = L_N` identically. -/
theorem skewedDoubling_edmd_exact_matrix {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) {ρ : ℝ}
    (hρ : ρ ≠ 0) (N : ℕ) :
    skewedDoublingScaleMat ρ N * (gramMat N)⁻¹ * edmdGMat (skewedDoublingFun a) N *
        skewedDoublingScaleMatInv ρ N =
      skewedDoublingTransferMat a ρ N := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hHinv : (gramMat N)⁻¹ * gramMat N = 1 :=
    Matrix.nonsing_inv_mul (gramMat N) ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMat N))
  have hVinvL : skewedDoublingScaleMat ρ N * skewedDoublingScaleMatInv ρ N = 1 := by
    ext i j
    simp only [skewedDoublingScaleMat, skewedDoublingScaleMatInv, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (pow_ne_zero i.val hρc)
    · rfl
  rw [edmdGMat_skewedDoubling_eq ha hρ N]
  calc
    skewedDoublingScaleMat ρ N * (gramMat N)⁻¹ *
        (gramMat N * skewedDoublingScaleMatInv ρ N *
          skewedDoublingTransferMat a ρ N * skewedDoublingScaleMat ρ N) *
        skewedDoublingScaleMatInv ρ N
      = (skewedDoublingScaleMat ρ N * ((gramMat N)⁻¹ * gramMat N) *
            skewedDoublingScaleMatInv ρ N) *
          skewedDoublingTransferMat a ρ N *
          (skewedDoublingScaleMat ρ N * skewedDoublingScaleMatInv ρ N) := by
        simp only [Matrix.mul_assoc]
    _ = skewedDoublingTransferMat a ρ N := by
        rw [hHinv, Matrix.mul_one, hVinvL, Matrix.one_mul, Matrix.mul_one]

/-- Exactness of infinite-node monomial EDMD for the skewed doubling map (`Ell2` operator form):
`V_N H_N† G_N V_N⁻¹ = P_N L P_N` identically (zero error for all `N`). -/
theorem skewedDoubling_edmd_exact_ell2 (a : ℝ) (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (r R : ℝ)
    (hr1 : 1 < r) (hrR : r < R)
    (hcontr : max (((1 + a) / 2) * R + (1 - a) / 2) (((1 - a) / 2) * R + (1 + a) / 2) ≤ r)
    {ρ : ℝ} (hρr : r < ρ) (hρR : ρ < R) (N : ℕ) :
    (((liftMatrix N (skewedDoublingScaleMat ρ N)).comp (gramOpNPseudoinv N)).comp
        (liftMatrix N (edmdGMat (skewedDoublingFun a) N))).comp
        (liftMatrix N (skewedDoublingScaleMatInv ρ N)) =
      ((projN N).comp
        (skewedDoublingTransferOp a ha r R hr1 hrR hcontr hρr hρR)).comp (projN N) := by
  have hρ : ρ ≠ 0 := by linarith
  have hpseud : gramOpNPseudoinv N = liftMatrix N (gramMat N)⁻¹ := by
    calc
      gramOpNPseudoinv N
        = (projN N).comp (gramOpNPseudoinv N) := (projN_comp_gramOpNPseudoinv N).symm
      _ = (liftMatrix N (gramMat N)⁻¹).comp ((gramOpN N).comp (gramOpNPseudoinv N)) := by
          rw [gramOpN_eq_liftMatrix, ← ContinuousLinearMap.comp_assoc, ← liftMatrix_mul,
            Matrix.nonsing_inv_mul (gramMat N)
              ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMat N)),
            liftMatrix_one, projN_comp_gramOpNPseudoinv]
      _ = (liftMatrix N (gramMat N)⁻¹).comp (projN N) := by
          rw [gramOpN_comp_gramOpNPseudoinv]
      _ = liftMatrix N (gramMat N)⁻¹ := liftMatrix_comp_projN N _
  rw [hpseud, ← liftMatrix_mul, ← liftMatrix_mul, ← liftMatrix_mul,
    skewedDoubling_edmd_exact_matrix ha hρ N,
    projN_comp_skewedDoublingTransferOp_comp_projN a ha r R hr1 hrR hcontr hρr hρR N]

/-- Characteristic polynomial of the finite-section transfer matrix `L_N` for the skewed doubling
map: its roots (with multiplicity) are the exact eigenvalues
`λ_k = ((1 + a) / 2)^{k + 1} + ((1 - a) / 2)^{k + 1}` for `k < N`. -/
theorem charpoly_skewedDoublingTransferMat (a : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (N : ℕ) :
    (skewedDoublingTransferMat a ρ N).charpoly =
      ∏ k : Fin N, (Polynomial.X - Polynomial.C (skewedDoublingEigenvalue a k.val)) := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (isUpperTriangular_skewedDoublingTransferMat a ρ N)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [skewedDoublingTransferMat_diag a hρ N k]

/-- Characteristic polynomial of the infinite-node monomial EDMD matrix `\hat H_N⁻¹ \hat G_N` for
the skewed doubling map: the first `N` EDMD eigenvalues coincide identically with the exact
transfer operator eigenvalues `λ_k = ((1 + a) / 2)^{k + 1} + ((1 - a) / 2)^{k + 1}`. -/
theorem charpoly_skewedDoubling_edmd {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (N : ℕ) :
    ((gramMat N)⁻¹ * edmdGMat (skewedDoublingFun a) N).charpoly =
      ∏ k : Fin N, (Polynomial.X - Polynomial.C (skewedDoublingEigenvalue a k.val)) := by
  have hV1 : skewedDoublingScaleMat 1 N = 1 := by
    ext i j; simp [skewedDoublingScaleMat, Matrix.diagonal_apply, Matrix.one_apply]
  have hV1inv : skewedDoublingScaleMatInv 1 N = 1 := by
    ext i j; simp [skewedDoublingScaleMatInv, Matrix.diagonal_apply, Matrix.one_apply]
  have heq := skewedDoubling_edmd_exact_matrix ha one_ne_zero N
  rw [hV1, hV1inv, Matrix.one_mul, Matrix.mul_one] at heq
  rw [heq, charpoly_skewedDoublingTransferMat a one_ne_zero N]

end SkewedDoublingExact

/-! ### 2. Interval Blaschke Map and Explicit Inverse Branches (Section 3.2) -/

section BlaschkeMap

/-- The symmetric interval Blaschke map `T_B` on `[-1, 1]` with deformation parameter
`μ ∈ (-1, 1)`. -/
def blaschkeMap (μ x : ℝ) : ℝ :=
  if x ≤ 0 then
    2 * x + 1 + (2 / Real.pi) *
      Real.arctan (μ * Real.sin (Real.pi * x) / (1 - μ * Real.cos (Real.pi * x)))
  else
    2 * x - 1 + (2 / Real.pi) *
      Real.arctan (μ * Real.sin (Real.pi * x) / (1 - μ * Real.cos (Real.pi * x)))

/-- Explicit inverse branches `φ_0, φ_1` of the interval Blaschke map `T_B` indexed by `ℓ : Fin 2`:
`φ_0(x) = x / 2 - arccos(μ cos(π x / 2)) / π` and
`φ_1(x) = x / 2 + arccos(μ cos(π x / 2)) / π`. -/
def blaschkeBranch (μ : ℝ) (ℓ : Fin 2) (x : ℝ) : ℝ :=
  x / 2 + ((-1 : ℝ) ^ (ℓ.val + 1)) * Real.arccos (μ * Real.cos (Real.pi * x / 2)) / Real.pi

private lemma abs_mu_cos_lt_one {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ) :
    |μ * Real.cos t| < 1 := by
  rw [abs_mul]
  calc |μ| * |Real.cos t|
      ≤ |μ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg μ)
    _ = |μ| := mul_one _
    _ < 1 := abs_lt.mpr hμ

private lemma one_sub_mu_cos_pos {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ) :
    0 < 1 - μ * Real.cos t := by
  linarith [(abs_lt.mp (abs_mu_cos_lt_one hμ t)).2]

private lemma arccos_mu_cos_mem_Ioo {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) (x : ℝ) :
    Real.arccos (μ * Real.cos (Real.pi * x / 2)) ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (abs_mu_cos_lt_one hμ (Real.pi * x / 2))
  exact ⟨Real.arccos_pos.mpr hhi, Real.arccos_lt_pi.mpr hlo⟩

/-- Each inverse branch `blaschkeBranch μ ℓ` maps `(-1, 1)` into its respective open branch
subinterval: `(-1, 0)` for `ℓ = 0` and `(0, 1)` for `ℓ = 1`. -/
theorem blaschkeBranch_mapsTo_Ioo {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) (ℓ : Fin 2)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (ℓ = 0 → blaschkeBranch μ ℓ x ∈ Set.Ioo (-1 : ℝ) 0) ∧
    (ℓ = 1 → blaschkeBranch μ ℓ x ∈ Set.Ioo (0 : ℝ) 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set θ : ℝ := Real.arccos (μ * Real.cos (Real.pi * x / 2))
  have hθ : θ ∈ Set.Ioo 0 Real.pi := arccos_mu_cos_mem_Ioo hμ x
  have hcos_pos : 0 < Real.cos (Real.pi * x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hcos_abs : Real.cos (Real.pi * x / 2) = Real.cos (Real.pi * |x| / 2) := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
    · rw [abs_of_neg hx0, show Real.pi * -x / 2 = -(Real.pi * x / 2) by ring, Real.cos_neg]
  have habs_x : |x| < 1 := abs_lt.mpr hx
  have hμ_bounds := abs_lt.mp (abs_mu_cos_lt_one hμ (Real.pi * x / 2))
  have hcosθ : Real.cos θ = μ * Real.cos (Real.pi * x / 2) :=
    Real.cos_arccos hμ_bounds.1.le hμ_bounds.2.le
  have hangle_lo : Real.pi * |x| / 2 < θ := by
    have h1 : Real.cos θ < Real.cos (Real.pi * |x| / 2) := by
      rw [hcosθ, ← hcos_abs]; nlinarith [hμ.2, hcos_pos]
    have hm1 : Real.pi * |x| / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, by nlinarith [abs_nonneg x]⟩
    have hm2 : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hθ.1.le, hθ.2.le⟩
    exact (Real.strictAntiOn_cos.lt_iff_gt hm2 hm1).mp h1
  have hangle_hi : θ < Real.pi - Real.pi * |x| / 2 := by
    have h1 : Real.cos (Real.pi - Real.pi * |x| / 2) < Real.cos θ := by
      rw [Real.cos_pi_sub, ← hcos_abs, hcosθ]; nlinarith [hμ.1, hcos_pos]
    have hm1 : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hθ.1.le, hθ.2.le⟩
    have hm2 : Real.pi - Real.pi * |x| / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by nlinarith [abs_lt.mpr hx], by nlinarith [abs_nonneg x]⟩
    exact (Real.strictAntiOn_cos.lt_iff_gt hm2 hm1).mp h1
  have hθ_gt_x : Real.pi * x / 2 < θ :=
    lt_of_le_of_lt (by nlinarith [le_abs_self x]) hangle_lo
  have hθ_gt_negx : -(Real.pi * x / 2) < θ :=
    lt_of_le_of_lt (by nlinarith [neg_le_abs x]) hangle_lo
  have hθ_lt_sub : θ < Real.pi - Real.pi * x / 2 :=
    lt_of_lt_of_le hangle_hi (by nlinarith [le_abs_self x])
  have hθ_lt_add : θ < Real.pi + Real.pi * x / 2 :=
    lt_of_lt_of_le hangle_hi (by nlinarith [neg_le_abs x])
  constructor
  · intro hℓ
    subst hℓ
    have hval : blaschkeBranch μ 0 x = (Real.pi * x / 2 - θ) / Real.pi := by
      simp only [blaschkeBranch, Fin.val_zero, zero_add, pow_one, neg_mul, one_mul, θ]
      field_simp [hpi.ne']; ring
    rw [hval]
    exact ⟨(lt_div_iff₀ hpi).mpr (by linarith), div_neg_of_neg_of_pos (by linarith) hpi⟩
  · intro hℓ
    subst hℓ
    have hval : blaschkeBranch μ 1 x = (Real.pi * x / 2 + θ) / Real.pi := by
      simp only [blaschkeBranch, Fin.val_one, θ]
      norm_num; field_simp [hpi.ne']
    rw [hval]
    exact ⟨div_pos (by linarith) hpi, (div_lt_iff₀ hpi).mpr (by linarith)⟩

/-- Left-inverse identity for the interval Blaschke map:
`T_B(φ_ℓ(x)) = x` for all `μ ∈ (-1, 1)`, `ℓ : Fin 2`, and `x ∈ (-1, 1)`. -/
theorem blaschkeMap_comp_blaschkeBranch {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) (ℓ : Fin 2)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    blaschkeMap μ (blaschkeBranch μ ℓ x) = x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set θ : ℝ := Real.arccos (μ * Real.cos (Real.pi * x / 2))
  have hθ : θ ∈ Set.Ioo 0 Real.pi := arccos_mu_cos_mem_Ioo hμ x
  have hμ_bounds := abs_lt.mp (abs_mu_cos_lt_one hμ (Real.pi * x / 2))
  have hcosθ : Real.cos θ = μ * Real.cos (Real.pi * x / 2) :=
    Real.cos_arccos hμ_bounds.1.le hμ_bounds.2.le
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hangle_arg : ∀ s : ℝ, s = 1 ∨ s = -1 →
      let y := x / 2 + s * θ / Real.pi
      μ * Real.sin (Real.pi * y) / (1 - μ * Real.cos (Real.pi * y)) =
        Real.tan (s * (Real.pi / 2 - θ)) := by
    intro s hs y
    have hpy : Real.pi * y = Real.pi * x / 2 + s * θ := by
      dsimp [y]; field_simp [hpi.ne']
    have hcos_sθ : Real.cos (s * θ) = Real.cos θ := by rcases hs with rfl | rfl <;> simp
    have hsin_sθ : Real.sin (s * θ) = s * Real.sin θ := by rcases hs with rfl | rfl <;> simp
    have htan_rhs : Real.tan (s * (Real.pi / 2 - θ)) = s * (Real.cos θ / Real.sin θ) := by
      have h1 : Real.tan (Real.pi / 2 - θ) = Real.cos θ / Real.sin θ := by
        rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      rcases hs with rfl | rfl
      · rw [one_mul, one_mul, h1]
      · rw [neg_one_mul, neg_one_mul, Real.tan_neg, h1]
    rw [hpy, htan_rhs, div_eq_iff (one_sub_mu_cos_pos hμ _).ne']
    have htrig :
        Real.sin (Real.pi * x / 2 + s * θ) =
          Real.sin (Real.pi * x / 2) * Real.cos θ +
            s * Real.cos (Real.pi * x / 2) * Real.sin θ := by
      rw [Real.sin_add, hcos_sθ, hsin_sθ]; ring
    have hctrig :
        Real.cos (Real.pi * x / 2 + s * θ) =
          Real.cos (Real.pi * x / 2) * Real.cos θ -
            s * Real.sin (Real.pi * x / 2) * Real.sin θ := by
      rw [Real.cos_add, hcos_sθ, hsin_sθ]; ring
    rw [htrig, hctrig]
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp [hsinθ.ne']
    calc
      μ * Real.sin θ *
          (Real.sin (Real.pi * x / 2) * Real.cos θ + s * Real.cos (Real.pi * x / 2) * Real.sin θ)
        = μ * Real.sin (Real.pi * x / 2) * Real.sin θ * Real.cos θ +
            s * (μ * Real.cos (Real.pi * x / 2)) * Real.sin θ ^ 2 := by ring
      _ = μ * Real.sin (Real.pi * x / 2) * Real.sin θ * Real.cos θ +
            s * Real.cos θ * (1 - Real.cos θ ^ 2) := by
          rw [← hcosθ, show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith]
      _ = s * Real.cos θ * (1 - Real.cos θ * (μ * Real.cos (Real.pi * x / 2))) +
            s ^ 2 * μ * Real.sin (Real.pi * x / 2) * Real.sin θ * Real.cos θ := by
          rw [hs2, ← hcosθ]; ring
      _ = Real.cos θ * s *
            (1 - μ * (Real.cos θ * Real.cos (Real.pi * x / 2) -
              Real.sin (Real.pi * x / 2) * s * Real.sin θ)) := by ring
  fin_cases ℓ
  · change blaschkeMap μ (blaschkeBranch μ 0 x) = x
    have hy_le : blaschkeBranch μ 0 x ≤ 0 := (blaschkeBranch_mapsTo_Ioo hμ 0 hx).1 rfl |>.2.le
    rw [blaschkeMap, ite_eq_left hy_le]
    have hbr : blaschkeBranch μ 0 x = x / 2 + (-1 : ℝ) * θ / Real.pi := by
      simp [blaschkeBranch, θ]
    rw [hbr, hangle_arg (-1) (Or.inr rfl),
      Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]
    field_simp [hpi.ne']; ring
  · change blaschkeMap μ (blaschkeBranch μ 1 x) = x
    have hy_notle : ¬ (blaschkeBranch μ 1 x ≤ 0) :=
      not_le.mpr ((blaschkeBranch_mapsTo_Ioo hμ 1 hx).2 rfl).1
    rw [blaschkeMap, ite_eq_right hy_notle]
    have hbr : blaschkeBranch μ 1 x = x / 2 + (1 : ℝ) * θ / Real.pi := by
      simp [blaschkeBranch, θ]
    rw [hbr, hangle_arg 1 (Or.inl rfl),
      Real.arctan_tan (by linarith [hθ.2]) (by linarith [hθ.1])]
    field_simp [hpi.ne']; ring

private lemma blaschkeMap_branch_strictMonoOn {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    StrictMonoOn (fun x ↦
      2 * x + (2 / Real.pi) *
        Real.arctan (μ * Real.sin (Real.pi * x) / (1 - μ * Real.cos (Real.pi * x))))
      (Set.Icc (-1 : ℝ) 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let f : ℝ → ℝ := fun x ↦
    2 * x + (2 / Real.pi) *
      Real.arctan (μ * Real.sin (Real.pi * x) / (1 - μ * Real.cos (Real.pi * x)))
  have hderiv : ∀ x : ℝ, HasDerivAt f
      (2 * ((1 - μ * Real.cos (Real.pi * x)) / ((1 - μ * Real.cos (Real.pi * x)) ^ 2 +
        (μ * Real.sin (Real.pi * x)) ^ 2))) x := by
    intro x
    have hden_pos := one_sub_mu_cos_pos hμ (Real.pi * x)
    have hden_ne : 1 - μ * Real.cos (Real.pi * x) ≠ 0 := hden_pos.ne'
    have hsin : HasDerivAt (fun t : ℝ ↦ μ * Real.sin (Real.pi * t))
        (μ * Real.cos (Real.pi * x) * Real.pi) x := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((hasDerivAt_id x).const_mul Real.pi).sin.const_mul μ
    have hcos : HasDerivAt (fun t : ℝ ↦ 1 - μ * Real.cos (Real.pi * t))
        (μ * Real.sin (Real.pi * x) * Real.pi) x := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (((hasDerivAt_id x).const_mul Real.pi).cos.const_mul μ).const_sub 1
    have harc := (hsin.div hcos hden_ne).arctan.const_mul (2 / Real.pi)
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    refine (hlin.add harc).congr_deriv ?_
    have hsc : Real.sin (Real.pi * x) ^ 2 + Real.cos (Real.pi * x) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    have hD_pos : 0 < (1 - μ * Real.cos (Real.pi * x)) ^ 2 + (μ * Real.sin (Real.pi * x)) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hden_pos) (sq_nonneg _)
    have hdiv_eval :
        ((fun t : ℝ ↦ μ * Real.sin (Real.pi * t)) /
          (fun t : ℝ ↦ 1 - μ * Real.cos (Real.pi * t))) x =
        μ * Real.sin (Real.pi * x) / (1 - μ * Real.cos (Real.pi * x)) := rfl
    rw [hdiv_eval]
    have h1q : 1 + (μ * Real.sin (Real.pi * x) / (1 - μ * Real.cos (Real.pi * x))) ^ 2 =
        ((1 - μ * Real.cos (Real.pi * x)) ^ 2 + (μ * Real.sin (Real.pi * x)) ^ 2) /
          (1 - μ * Real.cos (Real.pi * x)) ^ 2 := by
      field_simp [hden_ne]
    rw [h1q]
    field_simp [hpi.ne', hden_ne, hD_pos.ne']
    nlinarith [hsc]
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) hcont.continuousOn fun x _ ↦ ?_
  rw [(hderiv x).deriv]
  have hden_pos := one_sub_mu_cos_pos hμ (Real.pi * x)
  have hD_pos : 0 < (1 - μ * Real.cos (Real.pi * x)) ^ 2 + (μ * Real.sin (Real.pi * x)) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hden_pos) (sq_nonneg _)
  exact mul_pos (by norm_num) (div_pos hden_pos hD_pos)

/-- The interval Blaschke map `T_B` maps `[-1, 1]` into `[-1, 1]`. -/
theorem blaschkeMap_mapsTo_Icc {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    Set.MapsTo (blaschkeMap μ) (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := by
  have hmono := blaschkeMap_branch_strictMonoOn hμ
  intro x hx
  by_cases hx0 : x ≤ 0
  · rw [blaschkeMap, ite_eq_left hx0]
    have hL := hmono.monotoneOn (by norm_num) hx hx.1
    have hR := hmono.monotoneOn hx (by norm_num) hx0
    simp only [mul_neg, mul_one, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero, zero_div,
      Real.arctan_zero, add_zero, Real.sin_zero] at hL hR
    exact ⟨by linarith, by linarith⟩
  · rw [blaschkeMap, ite_eq_right hx0]
    push Not at hx0
    have hL := hmono (by norm_num) hx hx0
    have hR := hmono.monotoneOn hx (by norm_num) hx.2
    simp only [mul_zero, Real.sin_zero, zero_div, Real.arctan_zero, add_zero, mul_one,
      Real.sin_pi] at hL hR
    exact ⟨by linarith, by linarith⟩

/-- Right-inverse identity for the interval Blaschke map:
`φ_0(T_B(y)) = y` for `y ∈ (-1, 0)` and `φ_1(T_B(y)) = y` for `y ∈ (0, 1)`. -/
theorem blaschkeBranch_comp_blaschkeMap {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    (∀ y ∈ Set.Ioo (-1 : ℝ) 0, blaschkeBranch μ 0 (blaschkeMap μ y) = y) ∧
    (∀ y ∈ Set.Ioo (0 : ℝ) 1, blaschkeBranch μ 1 (blaschkeMap μ y) = y) := by
  have hmono := blaschkeMap_branch_strictMonoOn hμ
  constructor
  · intro y hy
    have hTy_mem : blaschkeMap μ y ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [blaschkeMap, ite_eq_left hy.2.le]
      have hL := hmono (by norm_num) ⟨hy.1.le, by linarith [hy.2]⟩ hy.1
      have hR := hmono ⟨hy.1.le, by linarith [hy.2]⟩ (by norm_num) hy.2
      simp only [mul_neg, mul_one, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero, zero_div,
        Real.arctan_zero, add_zero, Real.sin_zero] at hL hR
      exact ⟨by linarith, by linarith⟩
    set z := blaschkeBranch μ 0 (blaschkeMap μ y)
    have hz_mem : z ∈ Set.Ioo (-1 : ℝ) 0 := (blaschkeBranch_mapsTo_Ioo hμ 0 hTy_mem).1 rfl
    have hTz : blaschkeMap μ z = blaschkeMap μ y :=
      blaschkeMap_comp_blaschkeBranch hμ 0 hTy_mem
    rw [blaschkeMap, ite_eq_left hz_mem.2.le, blaschkeMap, ite_eq_left hy.2.le] at hTz
    exact hmono.injOn ⟨hz_mem.1.le, by linarith [hz_mem.2]⟩ ⟨hy.1.le, by linarith [hy.2]⟩
      (by linarith)
  · intro y hy
    have hTy_mem : blaschkeMap μ y ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [blaschkeMap, ite_eq_right (not_le.mpr hy.1)]
      have hL := hmono (by norm_num) ⟨by linarith [hy.1], hy.2.le⟩ hy.1
      have hR := hmono ⟨by linarith [hy.1], hy.2.le⟩ (by norm_num) hy.2
      simp only [mul_zero, Real.sin_zero, zero_div, Real.arctan_zero, add_zero, mul_one,
        Real.sin_pi] at hL hR
      exact ⟨by linarith, by linarith⟩
    set z := blaschkeBranch μ 1 (blaschkeMap μ y)
    have hz_mem : z ∈ Set.Ioo (0 : ℝ) 1 := (blaschkeBranch_mapsTo_Ioo hμ 1 hTy_mem).2 rfl
    have hTz : blaschkeMap μ z = blaschkeMap μ y :=
      blaschkeMap_comp_blaschkeBranch hμ 1 hTy_mem
    rw [blaschkeMap, ite_eq_right (not_le.mpr hz_mem.1), blaschkeMap,
      ite_eq_right (not_le.mpr hy.1)] at hTz
    exact hmono.injOn ⟨by linarith [hz_mem.1], hz_mem.2.le⟩ ⟨by linarith [hy.1], hy.2.le⟩
      (by linarith)

end BlaschkeMap

/-! ### 3. Fourier-Mode EDMD for the Skewed Doubling Map (Section 3.3) -/

section FourierEDMD

/-- Infinite-node Fourier-mode Gram matrix entry
`H_{kℓ}^{Fourier} = (1 / 2) ∫_{-1}^1 exp(i π k x) exp(-i π ℓ x) dx`. -/
def fourierGramEntry (k ℓ : ℤ) : ℂ :=
  (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1,
    Complex.exp (Complex.I * Real.pi * (k : ℂ) * (x : ℂ)) *
      Complex.exp (-Complex.I * Real.pi * (ℓ : ℂ) * (x : ℂ))

/-- Infinite-node Fourier-mode cross-correlation matrix entry
`G_{kℓ}^{Fourier} = (1 / 2) ∫_{-1}^1 exp(i π k T(x)) exp(-i π ℓ x) dx`. -/
def fourierCrossEntry (T : ℝ → ℝ) (k ℓ : ℤ) : ℂ :=
  (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1,
    Complex.exp (Complex.I * Real.pi * (k : ℂ) * (T x : ℂ)) *
      Complex.exp (-Complex.I * Real.pi * (ℓ : ℂ) * (x : ℂ))

private lemma half_integral_exp_I_mul_eq_sinc (α : ℝ) :
    (1 / 2 : ℂ) * ∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) =
      (Real.sinc α : ℂ) := by
  by_cases hα : α = 0
  · subst hα
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, Real.sinc_zero, Complex.ofReal_one]
    norm_num
  · have hsub :
        ∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) =
        (α : ℂ)⁻¹ * ∫ t in (-α)..α, Complex.exp ((t : ℂ) * Complex.I) := by
      have h := intervalIntegral.integral_comp_mul_left
        (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) hα (a := (-1 : ℝ)) (b := 1)
      simp only [mul_neg, mul_one, Complex.real_smul, Complex.ofReal_inv] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      congr 1; push_cast; ring
    rw [hsub, integral_exp_mul_I_eq_sinc α]
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    field_simp [hαc]

/-- Exact evaluation of the infinite-node Fourier Gram matrix: `H_{kℓ}^{Fourier} = δ_{kℓ}`. -/
theorem fourierGramEntry_eq (k ℓ : ℤ) :
    fourierGramEntry k ℓ = if k = ℓ then 1 else 0 := by
  rw [fourierGramEntry]
  have hcongr :
      ∫ x in (-1 : ℝ)..1,
          Complex.exp (Complex.I * Real.pi * (k : ℂ) * (x : ℂ)) *
            Complex.exp (-Complex.I * Real.pi * (ℓ : ℂ) * (x : ℂ)) =
      ∫ x in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (((Real.pi * ((k - ℓ : ℤ) : ℝ) : ℝ) : ℂ)) * (x : ℂ)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hcongr, half_integral_exp_I_mul_eq_sinc (Real.pi * ((k - ℓ : ℤ) : ℝ))]
  by_cases hkl : k = ℓ
  · subst hkl; simp [Real.sinc_zero]
  · rw [ite_eq_right hkl]
    have hne : Real.pi * ((k - ℓ : ℤ) : ℝ) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hkl))
    rw [Real.sinc_of_ne_zero hne, mul_comm, Real.sin_int_mul_pi, zero_div, Complex.ofReal_zero]

/-- Exact closed-form evaluation of the infinite-node Fourier cross-correlation matrix for the
skewed doubling map `T_D`:
`G_{kℓ} = ((1 + a) / 2) exp(i π ℓ (1 - a) / 2) sinc(π (k - ℓ (1 + a) / 2))`
`       + ((1 - a) / 2) exp(-i π ℓ (1 + a) / 2) sinc(π (k - ℓ (1 - a) / 2))`. -/
theorem fourierCrossEntry_skewedDoubling_eq {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (k ℓ : ℤ) :
    fourierCrossEntry (skewedDoublingFun a) k ℓ =
      (((1 + a) / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (ℓ : ℂ) * (((1 - a) / 2 : ℝ) : ℂ)) *
          (Real.sinc (Real.pi * ((k : ℝ) - (ℓ : ℝ) * ((1 + a) / 2))) : ℂ) +
      (((1 - a) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * Real.pi * (ℓ : ℂ) * (((1 + a) / 2 : ℝ) : ℂ)) *
          (Real.sinc (Real.pi * ((k : ℝ) - (ℓ : ℝ) * ((1 - a) / 2))) : ℂ) := by
  have h1a : 0 < 1 + a := by linarith [ha.1]
  have h2a : 0 < 1 - a := by linarith [ha.2]
  have h1a_ne : (1 + a) / 2 ≠ 0 := by linarith
  have h2a_ne : (1 - a) / 2 ≠ 0 := by linarith
  rw [fourierCrossEntry]
  let f : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * Real.pi * (k : ℂ) * (skewedDoublingFun a x : ℂ)) *
      Complex.exp (-Complex.I * Real.pi * (ℓ : ℂ) * (x : ℂ))
  let f₁ : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * Real.pi * (k : ℂ) * ((-1 + 2 * (x + 1) / (1 + a) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * Real.pi * (ℓ : ℂ) * (x : ℂ))
  let f₂ : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * Real.pi * (k : ℂ) * ((1 + 2 * (x - 1) / (1 - a) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * Real.pi * (ℓ : ℂ) * (x : ℂ))
  have hf_int1 : IntervalIntegrable f volume (-1) a := by
    refine (Continuous.intervalIntegrable (by fun_prop) _ _ :
      IntervalIntegrable f₁ volume (-1) a).congr_ae ?_
    rw [Set.uIoc_of_le ha.1.le]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
    simp only [f, f₁, skewedDoublingFun, ite_eq_left hx.2]
  have hf_int2 : IntervalIntegrable f volume a 1 := by
    refine (Continuous.intervalIntegrable (by fun_prop) _ _ :
      IntervalIntegrable f₂ volume a 1).congr_ae ?_
    rw [Set.uIoc_of_le ha.2.le]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
    simp only [f, f₂, skewedDoublingFun, ite_eq_right (not_le.mpr hx.1)]
  change (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1, f x = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2, mul_add]
  have hbranch1 :
      (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..a, f x =
        (((1 + a) / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (ℓ : ℂ) * (((1 - a) / 2 : ℝ) : ℂ)) *
          (Real.sinc (Real.pi * ((k : ℝ) - (ℓ : ℝ) * ((1 + a) / 2))) : ℂ) := by
    have hEq1 : ∫ x in (-1 : ℝ)..a, f x = ∫ x in (-1 : ℝ)..a, f₁ x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le ha.1.le] at hx
        simp only [f, f₁, skewedDoublingFun, ite_eq_left hx.2]
    rw [hEq1]
    have hsub1 := intervalIntegral.integral_comp_mul_add f₁ h1a_ne ((a - 1) / 2)
      (a := (-1 : ℝ)) (b := 1)
    rw [show (1 + a) / 2 * (-1 : ℝ) + (a - 1) / 2 = -1 by ring,
      show (1 + a) / 2 * (1 : ℝ) + (a - 1) / 2 = a by ring, Complex.real_smul,
      Complex.ofReal_inv] at hsub1
    have hmul : ∫ x in (-1 : ℝ)..a, f₁ x =
        (((1 + a) / 2 : ℝ) : ℂ) * ∫ u in (-1 : ℝ)..1, f₁ ((1 + a) / 2 * u + (a - 1) / 2) := by
      have hne : (((1 + a) / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1a_ne
      rw [hsub1]; field_simp [hne]
    rw [hmul]
    have hcongr1 :
        ∫ u in (-1 : ℝ)..1, f₁ ((1 + a) / 2 * u + (a - 1) / 2) =
        Complex.exp (Complex.I * Real.pi * (ℓ : ℂ) * (((1 - a) / 2 : ℝ) : ℂ)) *
          ∫ u in (-1 : ℝ)..1,
            Complex.exp (Complex.I *
              ((Real.pi * ((k : ℝ) - (ℓ : ℝ) * ((1 + a) / 2)) : ℝ) : ℂ) * (u : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [f₁]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [show -1 + 2 * (((1 + a) / 2) * u + (a - 1) / 2 + 1) / (1 + a) = u by
        field_simp [h1a.ne']; ring]
      push_cast; ring
    rw [hcongr1]
    have hgoal := half_integral_exp_I_mul_eq_sinc (Real.pi * ((k : ℝ) - (ℓ : ℝ) * ((1 + a) / 2)))
    rw [← hgoal]; ring
  have hbranch2 :
      (1 / 2 : ℂ) * ∫ x in a..1, f x =
        (((1 - a) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * Real.pi * (ℓ : ℂ) * (((1 + a) / 2 : ℝ) : ℂ)) *
          (Real.sinc (Real.pi * ((k : ℝ) - (ℓ : ℝ) * ((1 - a) / 2))) : ℂ) := by
    have hEq2 : ∫ x in a..1, f x = ∫ x in a..1, f₂ x := by
      rw [intervalIntegral.integral_of_le ha.2.le, intervalIntegral.integral_of_le ha.2.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        simp only [f, f₂, skewedDoublingFun, ite_eq_right (not_le.mpr hx.1)]
    rw [hEq2]
    have hsub2 := intervalIntegral.integral_comp_mul_add f₂ h2a_ne ((a + 1) / 2)
      (a := (-1 : ℝ)) (b := 1)
    rw [show (1 - a) / 2 * (-1 : ℝ) + (a + 1) / 2 = a by ring,
      show (1 - a) / 2 * (1 : ℝ) + (a + 1) / 2 = 1 by ring, Complex.real_smul,
      Complex.ofReal_inv] at hsub2
    have hmul : ∫ x in a..1, f₂ x =
        (((1 - a) / 2 : ℝ) : ℂ) * ∫ u in (-1 : ℝ)..1, f₂ ((1 - a) / 2 * u + (a + 1) / 2) := by
      have hne : (((1 - a) / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2a_ne
      rw [hsub2]; field_simp [hne]
    rw [hmul]
    have hcongr2 :
        ∫ u in (-1 : ℝ)..1, f₂ ((1 - a) / 2 * u + (a + 1) / 2) =
        Complex.exp (-Complex.I * Real.pi * (ℓ : ℂ) * (((1 + a) / 2 : ℝ) : ℂ)) *
          ∫ u in (-1 : ℝ)..1,
            Complex.exp (Complex.I *
              ((Real.pi * ((k : ℝ) - (ℓ : ℝ) * ((1 - a) / 2)) : ℝ) : ℂ) * (u : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [f₂]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [show 1 + 2 * (((1 - a) / 2) * u + (a + 1) / 2 - 1) / (1 - a) = u by
        field_simp [h2a.ne']; ring]
      push_cast; ring
    rw [hcongr2]
    have hgoal := half_integral_exp_I_mul_eq_sinc (Real.pi * ((k : ℝ) - (ℓ : ℝ) * ((1 - a) / 2)))
    rw [← hgoal]; ring
  rw [hbranch1, hbranch2]

/-- Exact wavenumber-halving formula for the symmetric doubling map (`a = 0`):
`G_{kℓ}^{Fourier} = (-1)^k` if `ℓ = 2 k`, and `0` otherwise. -/
theorem fourierCrossEntry_doubling_eq (k ℓ : ℤ) :
    fourierCrossEntry (skewedDoublingFun 0) k ℓ =
      if ℓ = 2 * k then (-1 : ℂ) ^ k else 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  rw [fourierCrossEntry_skewedDoubling_eq h0 k ℓ]
  simp only [add_zero, sub_zero]
  have hfactor :
      (((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * Real.pi * (ℓ : ℂ) * ((1 / 2 : ℝ) : ℂ)) *
          (Real.sinc (Real.pi * ((k : ℝ) - (ℓ : ℝ) * (1 / 2))) : ℂ) +
        ((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * Real.pi * (ℓ : ℂ) * ((1 / 2 : ℝ) : ℂ)) *
          (Real.sinc (Real.pi * ((k : ℝ) - (ℓ : ℝ) * (1 / 2))) : ℂ)) =
      (Complex.cos (((ℓ : ℝ) * Real.pi / 2 : ℝ) : ℂ)) *
        (Real.sinc (Real.pi * ((k : ℝ) - (ℓ : ℝ) / 2)) : ℂ) := by
    rw [Complex.cos]
    have h1 : Complex.I * Real.pi * (ℓ : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        (((ℓ : ℝ) * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : -Complex.I * Real.pi * (ℓ : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        -((((ℓ : ℝ) * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    have h3 : (k : ℝ) - (ℓ : ℝ) * (1 / 2) = (k : ℝ) - (ℓ : ℝ) / 2 := by ring
    have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
    rw [h1, h2, h3, hhalf, neg_mul]
    ring
  rw [hfactor]
  rcases Int.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hcos : Complex.cos ((((m + m : ℤ) : ℝ) * Real.pi / 2 : ℝ) : ℂ) = (-1 : ℂ) ^ m := by
      have harg : (((m + m : ℤ) : ℝ) * Real.pi / 2 : ℝ) = (m : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg, ← Complex.ofReal_cos, Real.cos_int_mul_pi, Complex.ofReal_zpow,
        Complex.ofReal_neg, Complex.ofReal_one]
    rw [hcos, show Real.pi * ((k : ℝ) - ((m + m : ℤ) : ℝ) / 2) = ((k - m : ℤ) : ℝ) * Real.pi by
      push_cast; ring]
    by_cases hkm : k = m
    · subst hkm; simp [show k + k = 2 * k by omega, Real.sinc_zero]
    · rw [ite_eq_right (show m + m ≠ 2 * k by omega)]
      have hne : ((k - m : ℤ) : ℝ) * Real.pi ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hkm)) Real.pi_ne_zero
      rw [Real.sinc_of_ne_zero hne, Real.sin_int_mul_pi, zero_div, Complex.ofReal_zero, mul_zero]
  · rw [ite_eq_right (show 2 * m + 1 ≠ 2 * k by omega)]
    have harg : (((2 * m + 1 : ℤ) : ℝ) * Real.pi / 2 : ℝ) =
        (m : ℝ) * Real.pi + Real.pi / 2 := by push_cast; ring
    rw [harg, ← Complex.ofReal_cos, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero,
      Complex.ofReal_zero, zero_mul]

/-- The `(2 K + 1) × (2 K + 1)` symmetric Fourier-mode EDMD matrix `G_{2 K + 1}` for the
symmetric doubling map `a = 0`, indexed by `i, j : Fin (2 * K + 1)` corresponding to wavenumbers
`k = i - K` and `ℓ = j - K`. -/
def fourierCrossMatDoubling (K : ℕ) : Matrix (Fin (2 * K + 1)) (Fin (2 * K + 1)) ℂ :=
  Matrix.of fun i j ↦ fourierCrossEntry (skewedDoublingFun 0) ((i.val : ℤ) - K) ((j.val : ℤ) - K)

/-- For the symmetric doubling map (`a = 0`), the `(2 K + 1) × (2 K + 1)` Fourier-mode EDMD matrix
has characteristic polynomial `(X - 1) * X ^ (2 * K)`, confirming that its spectrum consists of a
single simple eigenvalue `1` (at wavenumber `0`) and a `2 K`-fold degenerate eigenvalue `0`. -/
theorem charpoly_fourierCrossMatDoubling (K : ℕ) :
    (fourierCrossMatDoubling K).charpoly = (Polynomial.X - 1) * Polynomial.X ^ (2 * K) := by
  let b : Fin (2 * K + 1) → ℕ := fun i ↦ ((i.val : ℤ) - (K : ℤ)).natAbs
  have hbt : (fourierCrossMatDoubling K).BlockTriangular b := by
    intro i j hij
    simp only [fourierCrossMatDoubling, Matrix.of_apply, fourierCrossEntry_doubling_eq]
    have hne : (j.val : ℤ) - (K : ℤ) ≠ 2 * ((i.val : ℤ) - (K : ℤ)) := by
      intro heq
      have habs : b j = 2 * b i := by dsimp [b]; rw [heq, Int.natAbs_mul]; norm_num
      omega
    rw [ite_eq_right hne]
  rw [hbt.charpoly]
  have himg : Finset.image b Finset.univ = Finset.range (K + 1) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; dsimp [b]; omega
    · intro hn; exact ⟨⟨K + n, by omega⟩, by dsimp [b]; omega⟩
  rw [himg, Finset.prod_range_succ']
  have hblock0 :
      ((fourierCrossMatDoubling K).toSquareBlock b 0).charpoly = Polynomial.X - 1 := by
    let M0 := (fourierCrossMatDoubling K).toSquareBlock b 0
    have hcard : Fintype.card {i : Fin (2 * K + 1) // b i = 0} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨⟨K, by omega⟩, by dsimp [b]; omega⟩, ?_⟩
      rintro ⟨⟨iv, hiv⟩, hi⟩
      apply Subtype.ext; apply Fin.ext; change iv = K; dsimp [b] at hi; omega
    let e : {i : Fin (2 * K + 1) // b i = 0} ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
    change M0.charpoly = _
    rw [(Matrix.charpoly_reindex e M0).symm, Matrix.charpoly_of_isUpperTriangular]
    · rw [Fin.prod_univ_one]
      have hdiag : (M0.reindex e e) 0 0 = 1 := by
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, M0, Matrix.toSquareBlock_def,
          Matrix.of_apply, fourierCrossMatDoubling, fourierCrossEntry_doubling_eq]
        have hval : ((e.symm 0).1.val : ℤ) - (K : ℤ) = 0 := by
          have hb0 := (e.symm 0).2; dsimp [b] at hb0; omega
        simp [hval]
      rw [hdiag, map_one]
    · intro i j hij; fin_cases i; fin_cases j; simp at hij
  have hblock_pos : ∀ m ∈ Finset.range K,
      ((fourierCrossMatDoubling K).toSquareBlock b (m + 1)).charpoly = Polynomial.X ^ 2 := by
    intro m hm
    have hmK : m < K := Finset.mem_range.mp hm
    have hzero : (fourierCrossMatDoubling K).toSquareBlock b (m + 1) = 0 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.zero_apply,
        fourierCrossMatDoubling, fourierCrossEntry_doubling_eq]
      have hne : (j.val : ℤ) - (K : ℤ) ≠ 2 * ((i.val : ℤ) - (K : ℤ)) := by
        intro heq
        have habs : b j = 2 * b i := by dsimp [b]; rw [heq, Int.natAbs_mul]; norm_num
        omega
      rw [ite_eq_right hne]
    have hcard : Fintype.card {i : Fin (2 * K + 1) // b i = m + 1} = 2 := by
      let i₁ : {i : Fin (2 * K + 1) // b i = m + 1} :=
        ⟨⟨K - (m + 1), by omega⟩, by dsimp [b]; omega⟩
      let i₂ : {i : Fin (2 * K + 1) // b i = m + 1} :=
        ⟨⟨K + (m + 1), by omega⟩, by dsimp [b]; omega⟩
      have hne : i₁ ≠ i₂ := fun heq ↦ by
        have hval := congrArg (fun x : {i : Fin (2 * K + 1) // b i = m + 1} ↦ x.1.val) heq
        dsimp [i₁, i₂] at hval; omega
      have huniv : (Finset.univ : Finset {i : Fin (2 * K + 1) // b i = m + 1}) = {i₁, i₂} := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        dsimp [b] at hi
        by_cases hle : i.val ≤ K
        · left; apply Subtype.ext; apply Fin.ext; dsimp [i₁]; omega
        · right; apply Subtype.ext; apply Fin.ext; dsimp [i₂]; omega
      rw [← Finset.card_univ, huniv, Finset.card_pair hne]
    rw [hzero, Matrix.charpoly_zero, hcard]
  rw [hblock0, Finset.prod_congr rfl hblock_pos, Finset.prod_const, Finset.card_range,
    ← pow_mul, mul_comm 2 K, mul_comm]

end FourierEDMD

end Papers.arxiv_2404_08512
