module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Ye, Shubin Fu, Eric T. Chung, "A
   fast cosine transformation accelerated method for predicting effective thermal conductivity",
   arXiv:2404.02433, https://arxiv.org/abs/2404.02433. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2404_02433.CosineSolver
public import Papers.arxiv_2404_02433.Preconditioner

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two-Sided Condition Number Estimates for the 3D TPFA System

Formalization of Proposition 3.3 from Section 3.2 of Ye, Fu, and Chung
(`arXiv:2404.02433`), establishing mesh- and contrast-explicit two-sided spectral condition
number bounds `C₁ (K' / K'') (Nz)² ≤ Cond(A) ≤ C₂ (K'' / K') (Nz)²` for the three-dimensional
Two-Point Flux-Approximation (TPFA) system matrix on structured `Nx × Ny × Nz` voxel grids.

## Main declarations
* `minEigenvalue_le_minEigenvalue_of_forall_dotProduct_le`,
  `maxEigenvalue_le_maxEigenvalue_of_forall_dotProduct_le`,
  `spectralCond_mem_Icc_of_quadratic_sandwich`, `tpfaMatrix_quadratic_sandwich_unitReference`:
  Loewner / Rayleigh eigenvalue monotonicity, two-sided SPD condition-number sandwich, and
  harmonic-mean quadratic comparison against `refMatrix Nx Ny Nz unitReference`.
* `refBilinear_unitReference_le_twelve_mul_dotProduct`, `unitCornerIndicator`,
  `maxEigenvalue_refMatrix_unitReference_mem_Icc`: two-sided `O(1)` bounds `2 ≤ λ_max(B) ≤ 12`.
* `endpointDiag`, `refFiberZMatrix_unitReference_eq_poissonTridiag_add_endpointDiag`,
  `refTridiagFiber_unitReference_eq`, `minEigenvalue_refMatrix_unitReference_eq`,
  `one_div_sq_le_minEigenvalue_refMatrix_unitReference`, `minEigenvalue_refMatrix_unitReference_le`:
  2D DCT block-diagonal reduction `λ_min(B) = λ_min(T_{0,0})`, decomposition `T_{0,0} = B + C`,
  and two-sided `Θ((Nz)⁻²)` bounds `1 / Nz² ≤ λ_min(B) ≤ 3 π² / Nz²`.
* `condLowerConst`, `condUpperConst`, `prop_cond_explicit`, `prop_cond_l2CondNumber`,
  `prop_cond_precondCondNumber_one`, `prop_cond`, `prop_cond_heterogeneous_twoByTwoByTwo_witness`:
  Proposition 3.3 in explicit `PosDef.spectralCond`, `Matrix.l2CondNumber`, `precondCondNumber 1`,
  and universal-constant existential forms, plus a heterogeneous `2 × 2 × 2` witness.

## Source correspondence & errata
* `main-text.tex` (`arXiv:2404.02433`, Section 3.2, lines
  534–583): Proposition 3.3 and every step of its proof (establishing the
  lower bound `\ge c_4 |\mathtt{p}^*|^2` in `two_le_refBilinear_unitReference_unitCornerIndicator`
  where line 550's proof prose prints `\le c_4`).
* Source discrepancies: None in Proposition 3.3's statement.
-/
public section
namespace Papers.arxiv_2404_02433
open Matrix NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. Loewner / Rayleigh Two-Sided Condition-Number Sandwich -/

/-- Monotonicity of `IsSymm.minEigenvalue` under quadratic-form dominance on `[Nonempty I]`. -/
theorem minEigenvalue_le_minEigenvalue_of_forall_dotProduct_le {I : Type*} [Fintype I] [Nonempty I]
    {M N : Matrix I I ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hquad : ∀ p : I → ℝ, dotProduct p (M *ᵥ p) ≤ dotProduct p (N *ᵥ p)) :
    hM.minEigenvalue ≤ hN.minEigenvalue := by
  exact hN.le_minEigenvalue_of_forall_dotProduct_le fun p ↦
    (hM.minEigenvalue_mul_dotProduct_le p).trans (hquad p)
/-- Monotonicity of `IsSymm.maxEigenvalue` under quadratic-form dominance on `[Nonempty I]`. -/
theorem maxEigenvalue_le_maxEigenvalue_of_forall_dotProduct_le {I : Type*} [Fintype I] [Nonempty I]
    {M N : Matrix I I ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hquad : ∀ p : I → ℝ, dotProduct p (M *ᵥ p) ≤ dotProduct p (N *ᵥ p)) :
    hM.maxEigenvalue ≤ hN.maxEigenvalue := by
  exact hM.maxEigenvalue_le_of_forall_le_dotProduct fun p ↦
    (hquad p).trans (hN.dotProduct_mulVec_le_maxEigenvalue_mul p)
/-- Two-sided SPD spectral condition-number sandwich under quadratic-form dominance
`pᵀ B' p ≤ pᵀ A p ≤ pᵀ B'' p`: `λ_max(B') / λ_min(B'') ≤ κ₂(A) ≤ λ_max(B'') / λ_min(B')`. -/
theorem spectralCond_mem_Icc_of_quadratic_sandwich {I : Type*} [Fintype I] [Nonempty I]
    {B' A B'' : Matrix I I ℝ} (hB' : B'.PosDef) (hA : A.PosDef) (hB'' : B''.PosDef)
    (hsandwich : ∀ p : I → ℝ, dotProduct p (B' *ᵥ p) ≤ dotProduct p (A *ᵥ p) ∧
      dotProduct p (A *ᵥ p) ≤ dotProduct p (B'' *ᵥ p)) :
    hB'.isHermitian.isSymm.maxEigenvalue / hB''.isHermitian.isSymm.minEigenvalue ≤
        hA.spectralCond ∧
      hA.spectralCond ≤
        hB''.isHermitian.isSymm.maxEigenvalue / hB'.isHermitian.isSymm.minEigenvalue := by
  have hmin₁ := minEigenvalue_le_minEigenvalue_of_forall_dotProduct_le
    hB'.isHermitian.isSymm hA.isHermitian.isSymm fun p ↦ (hsandwich p).1
  have hmin₂ := minEigenvalue_le_minEigenvalue_of_forall_dotProduct_le
    hA.isHermitian.isSymm hB''.isHermitian.isSymm fun p ↦ (hsandwich p).2
  have hmax₁ := maxEigenvalue_le_maxEigenvalue_of_forall_dotProduct_le
    hB'.isHermitian.isSymm hA.isHermitian.isSymm fun p ↦ (hsandwich p).1
  have hmax₂ := maxEigenvalue_le_maxEigenvalue_of_forall_dotProduct_le
    hA.isHermitian.isSymm hB''.isHermitian.isSymm fun p ↦ (hsandwich p).2
  rw [PosDef.spectralCond_def]
  exact ⟨div_le_div₀ hA.maxEigenvalue_pos.le hmax₁ hA.isSymm_minEigenvalue_pos hmin₂,
    div_le_div₀ hB''.maxEigenvalue_pos.le hmax₂ hB'.isSymm_minEigenvalue_pos hmin₁⟩
/-- Scalar-multiple specialization of `spectralCond_mem_Icc_of_quadratic_sandwich`: if `0 < K'` and
`K' (pᵀ B p) ≤ pᵀ A p ≤ K'' (pᵀ B p)` for all `p`, then
`(K' / K'') κ₂(B) ≤ κ₂(A) ≤ (K'' / K') κ₂(B)`. -/
theorem spectralCond_sandwich_of_scalar_quadratic_bounds {I : Type*} [Fintype I] [Nonempty I]
    {B A : Matrix I I ℝ} (hB : B.PosDef) (hA : A.PosDef) {K' K'' : ℝ} (hK' : 0 < K')
    (hquad : ∀ p : I → ℝ, K' * dotProduct p (B *ᵥ p) ≤ dotProduct p (A *ᵥ p) ∧
      dotProduct p (A *ᵥ p) ≤ K'' * dotProduct p (B *ᵥ p)) :
    (K' / K'') * hB.spectralCond ≤ hA.spectralCond ∧
      hA.spectralCond ≤ (K'' / K') * hB.spectralCond := by
  obtain ⟨v, hv1, _⟩ := hB.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hvB : 0 < dotProduct v (B *ᵥ v) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos (fun h0 ↦ by simp [h0] at hv1)
  have hK'' : 0 < K'' := hK'.trans_le (le_of_mul_le_mul_right ((hquad v).1.trans (hquad v).2) hvB)
  have hB' : (K' • B).PosDef := hB.smul hK'
  have hB'' : (K'' • B).PosDef := hB.smul hK''
  have hsand := spectralCond_mem_Icc_of_quadratic_sandwich hB' hA hB'' fun p ↦ by
    simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using hquad p
  have hsymB' : hB'.isHermitian.isSymm = hB.isHermitian.isSymm.smul K' := rfl
  have hsymB'' : hB''.isHermitian.isSymm = hB.isHermitian.isSymm.smul K'' := rfl
  rw [hsymB', hsymB'', hB.isHermitian.isSymm.maxEigenvalue_smul hK'.le,
    hB.isHermitian.isSymm.minEigenvalue_smul hK''.le,
    hB.isHermitian.isSymm.maxEigenvalue_smul hK''.le,
    hB.isHermitian.isSymm.minEigenvalue_smul hK'.le,
    mul_div_mul_comm, mul_div_mul_comm, ← PosDef.spectralCond_def] at hsand
  exact hsand
private lemma mul_refBilinear_unit {Nx Ny Nz : ℕ} (c : ℝ) (p : GridIndex Nx Ny Nz → ℝ) :
    c * refBilinear unitReference p p = refBilinear ⟨c, c, c, c, c⟩ p p := by
  by_cases h0 : 0 < Nz <;>
    simp [refBilinear_def, refBilinearStar_def, refBilinearIn_def, refBilinearOut_def, h0] <;> ring
private lemma sum3_le_cb {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] {f g : A → B → C → ℝ}
    (h : ∀ i j k, f i j k ≤ g i j k) : (∑ i, ∑ j, ∑ k, f i j k) ≤ ∑ i, ∑ j, ∑ k, g i j k :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ h i j k
private lemma sum2_le_cb {A B : Type*} [Fintype A] [Fintype B] {f g : A → B → ℝ}
    (h : ∀ i j, f i j ≤ g i j) : (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, g i j :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j
/-- Harmonic-mean quadratic comparison against `unitReference` whenever all elementwise
conductivities lie in `[K', K'']` (`0 < K'`). -/
theorem tpfaBilinear_sandwich_unitReference {Nx Ny Nz : ℕ} {K' K'' : ℝ} (hK' : 0 < K')
    {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκ : ∀ idx, κx idx ∈ Set.Icc K' K'' ∧ κy idx ∈ Set.Icc K' K'' ∧ κz idx ∈ Set.Icc K' K'')
    (p : GridIndex Nx Ny Nz → ℝ) :
    K' * refBilinear unitReference p p ≤ tpfaBilinear κx κy κz p p ∧
      tpfaBilinear κx κy κz p p ≤ K'' * refBilinear unitReference p p := by
  have hx : ∀ i j k, harmonicFaceX κx i j k ∈ Set.Icc K' K'' := fun _ _ _ ↦ by
    rw [harmonicFaceX_def]; exact harmonicMean_mem_Icc hK' (hκ _).1 (hκ _).1
  have hy : ∀ i j k, harmonicFaceY κy i j k ∈ Set.Icc K' K'' := fun _ _ _ ↦ by
    rw [harmonicFaceY_def]; exact harmonicMean_mem_Icc hK' (hκ _).2.1 (hκ _).2.1
  have hz : ∀ i j k, harmonicFaceZ κz i j k ∈ Set.Icc K' K'' := fun _ _ _ ↦ by
    rw [harmonicFaceZ_def]; exact harmonicMean_mem_Icc hK' (hκ _).2.2 (hκ _).2.2
  have hq : ∀ {a b d : ℝ}, a ≤ b → a * (d * d) ≤ b * (d * d) := fun h ↦
    mul_le_mul_of_nonneg_right h (mul_self_nonneg _)
  rw [mul_refBilinear_unit K', mul_refBilinear_unit K'', refBilinear_def, refBilinear_def,
    tpfaBilinear_def, refBilinearStar_def, refBilinearStar_def, tpfaBilinearStar_def,
    refBilinearIn_def, refBilinearIn_def, tpfaBilinearIn_def, refBilinearOut_def,
    refBilinearOut_def, tpfaBilinearOut_def]; simp only [Finset.mul_sum]
  by_cases hNz : 0 < Nz
  · simp only [hNz, ↓reduceDIte]
    exact ⟨add_le_add (add_le_add (add_le_add (add_le_add
          (sum3_le_cb fun i j k ↦ by simpa only [mul_assoc] using hq (hx i j k).1)
          (sum3_le_cb fun i j k ↦ by simpa only [mul_assoc] using hq (hy i j k).1))
          (sum3_le_cb fun i j k ↦ by simpa only [mul_assoc] using hq (hz i j k).1))
        (sum2_le_cb fun _ _ ↦ by
          simpa only [mul_assoc] using hq (mul_le_mul_of_nonneg_left (hκ _).2.2.1 zero_le_two)))
        (sum2_le_cb fun _ _ ↦ by
          simpa only [mul_assoc] using hq (mul_le_mul_of_nonneg_left (hκ _).2.2.1 zero_le_two)),
      add_le_add (add_le_add (add_le_add (add_le_add
          (sum3_le_cb fun i j k ↦ by simpa only [mul_assoc] using hq (hx i j k).2)
          (sum3_le_cb fun i j k ↦ by simpa only [mul_assoc] using hq (hy i j k).2))
          (sum3_le_cb fun i j k ↦ by simpa only [mul_assoc] using hq (hz i j k).2))
        (sum2_le_cb fun _ _ ↦ by
          simpa only [mul_assoc] using hq (mul_le_mul_of_nonneg_left (hκ _).2.2.2 zero_le_two)))
        (sum2_le_cb fun _ _ ↦ by
          simpa only [mul_assoc] using hq (mul_le_mul_of_nonneg_left (hκ _).2.2.2 zero_le_two))⟩
  · simp only [hNz, ↓reduceDIte, add_zero]
    exact ⟨add_le_add (add_le_add
        (sum3_le_cb fun i j k ↦ by simpa only [mul_assoc] using hq (hx i j k).1)
        (sum3_le_cb fun i j k ↦ by simpa only [mul_assoc] using hq (hy i j k).1))
        (sum3_le_cb fun i j k ↦ by simpa only [mul_assoc] using hq (hz i j k).1),
      add_le_add (add_le_add
        (sum3_le_cb fun i j k ↦ by simpa only [mul_assoc] using hq (hx i j k).2)
        (sum3_le_cb fun i j k ↦ by simpa only [mul_assoc] using hq (hy i j k).2))
        (sum3_le_cb fun i j k ↦ by simpa only [mul_assoc] using hq (hz i j k).2)⟩
/-- Matrix quadratic-form sandwich `K' (pᵀ B p) ≤ pᵀ A p ≤ K'' (pᵀ B p)` between
`B = refMatrix Nx Ny Nz unitReference` and `A = tpfaMatrix κx κy κz`. -/
theorem tpfaMatrix_quadratic_sandwich_unitReference {Nx Ny Nz : ℕ} {K' K'' : ℝ} (hK' : 0 < K')
    {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκ : ∀ idx, κx idx ∈ Set.Icc K' K'' ∧ κy idx ∈ Set.Icc K' K'' ∧ κz idx ∈ Set.Icc K' K'')
    (p : GridIndex Nx Ny Nz → ℝ) :
    K' * dotProduct p (refMatrix Nx Ny Nz unitReference *ᵥ p) ≤
        dotProduct p (tpfaMatrix κx κy κz *ᵥ p) ∧
      dotProduct p (tpfaMatrix κx κy κz *ᵥ p) ≤
        K'' * dotProduct p (refMatrix Nx Ny Nz unitReference *ᵥ p) := by
  simpa only [dotProduct_refMatrix_mulVec, dotProduct_tpfaMatrix_mulVec] using
    tpfaBilinear_sandwich_unitReference hK' hκ p
/-- Reduction of the spectral condition number of `tpfaMatrix κx κy κz` to that of
`B = refMatrix Nx Ny Nz unitReference`: `(K' / K'') κ₂(B) ≤ κ₂(A) ≤ (K'' / K') κ₂(B)`. -/
theorem spectralCond_tpfaMatrix_sandwich_unitReference {Nx Ny Nz : ℕ}
    [NeZero Nx] [NeZero Ny] [NeZero Nz] {K' K'' : ℝ} (hK' : 0 < K')
    {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκ : ∀ idx, κx idx ∈ Set.Icc K' K'' ∧ κy idx ∈ Set.Icc K' K'' ∧ κz idx ∈ Set.Icc K' K'') :
    let hB := posDef_refMatrix Nx Ny Nz isPositive_unitReference
    let hA := posDef_tpfaMatrix (fun idx ↦ hK'.trans_le (hκ idx).1.1)
      (fun idx ↦ hK'.trans_le (hκ idx).2.1.1) (fun idx ↦ hK'.trans_le (hκ idx).2.2.1)
    (K' / K'') * hB.spectralCond ≤ hA.spectralCond ∧
      hA.spectralCond ≤ (K'' / K') * hB.spectralCond := by
  exact spectralCond_sandwich_of_scalar_quadratic_bounds
    (posDef_refMatrix Nx Ny Nz isPositive_unitReference)
    (posDef_tpfaMatrix (fun idx ↦ hK'.trans_le (hκ idx).1.1)
      (fun idx ↦ hK'.trans_le (hκ idx).2.1.1) (fun idx ↦ hK'.trans_le (hκ idx).2.2.1))
    hK' (tpfaMatrix_quadratic_sandwich_unitReference hK' hκ)

/-! ### 2. Two-Sided Estimate of `\lambda_{\max}(\mathtt{B})` -/

private lemma sum_diff_robin_le_four_mul_sum_sq (n : ℕ) (u : Fin (n + 1) → ℝ) :
    (∑ k : Fin (n + 1 - 1), (u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩) *
        (u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩)) +
        2 * (u ⟨0, Nat.succ_pos n⟩ * u ⟨0, Nat.succ_pos n⟩) +
        2 * (u ⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩ *
          u ⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩) ≤
      4 * ∑ k : Fin (n + 1), u k * u k := by
  have h1 := Fin.sum_univ_succ fun k : Fin (n + 1) ↦ u k * u k
  have h2 := Fin.sum_univ_castSucc fun k : Fin (n + 1) ↦ u k * u k
  have hdiff : (∑ k : Fin n, (u k.succ - u k.castSucc) * (u k.succ - u k.castSucc)) ≤
      2 * (∑ k : Fin n, u k.succ * u k.succ) + 2 * (∑ k : Fin n, u k.castSucc * u k.castSucc) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by nlinarith [mul_self_nonneg (u k.succ + u k.castSucc)]
  change (∑ k : Fin n, (u k.succ - u k.castSucc) * (u k.succ - u k.castSucc)) +
      2 * (u 0 * u 0) + 2 * (u (Fin.last n) * u (Fin.last n)) ≤
    4 * ∑ k : Fin (n + 1), u k * u k
  linarith
private lemma sum_diff_le_four_mul_sum_sq (N : ℕ) (u : Fin N → ℝ) :
    (∑ i : Fin (N - 1), (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1, by omega⟩) *
        (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1, by omega⟩)) ≤ 4 * ∑ i : Fin N, u i * u i := by
  cases N with
  | zero => simp
  | succ n =>
    linarith [sum_diff_robin_le_four_mul_sum_sq n u, mul_self_nonneg (u ⟨0, Nat.succ_pos n⟩),
      mul_self_nonneg (u ⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩)]
private lemma sum3_swap13 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ b : β, ∑ c : γ, ∑ a : α, f a b c :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
/-- Upper quadratic-form bound `a_{\mathrm{ref}}(p, p) ≤ 12 (p ⬝ᵥ p)` for `unitReference` across all
grid dimensions `Nx, Ny, Nz` (including `Nz = 1` as well as `Nz ≥ 2`). -/
theorem refBilinear_unitReference_le_twelve_mul_dotProduct {Nx Ny Nz : ℕ}
    (p : GridIndex Nx Ny Nz → ℝ) : refBilinear unitReference p p ≤ 12 * dotProduct p p := by
  have hdot : dotProduct p p = ∑ i, ∑ j, ∑ k, p (i, j, k) * p (i, j, k) := by
    simp only [dotProduct, Fintype.sum_prod_type]
  have hx : (∑ i : Fin (Nx - 1), ∑ j : Fin Ny, ∑ k : Fin Nz,
        (p (⟨i.1 + 1, by omega⟩, j, k) - p (⟨i.1, by omega⟩, j, k)) *
          (p (⟨i.1 + 1, by omega⟩, j, k) - p (⟨i.1, by omega⟩, j, k))) ≤ 4 * dotProduct p p := by
    rw [sum3_swap13]
    refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
      sum_diff_le_four_mul_sum_sq Nx fun i ↦ p (i, j, k)).trans_eq ?_
    rw [hdot, sum3_swap13 (fun i j k ↦ p (i, j, k) * p (i, j, k)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  have hy : (∑ i : Fin Nx, ∑ j : Fin (Ny - 1), ∑ k : Fin Nz,
        (p (i, ⟨j.1 + 1, by omega⟩, k) - p (i, ⟨j.1, by omega⟩, k)) *
          (p (i, ⟨j.1 + 1, by omega⟩, k) - p (i, ⟨j.1, by omega⟩, k))) ≤ 4 * dotProduct p p := by
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
      sum_diff_le_four_mul_sum_sq Ny fun j ↦ p (i, j, k)).trans_eq ?_
    rw [hdot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_comm (f := fun j k ↦ p (i, j, k) * p (i, j, k)), Finset.mul_sum]
  have hz : (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin (Nz - 1),
        (p (i, j, ⟨k.1 + 1, by omega⟩) - p (i, j, ⟨k.1, by omega⟩)) *
          (p (i, j, ⟨k.1 + 1, by omega⟩) - p (i, j, ⟨k.1, by omega⟩))) +
      refBilinearIn unitReference p p + refBilinearOut unitReference p p ≤ 4 * dotProduct p p := by
    cases Nz with
    | zero => rw [hdot]; simp [refBilinearIn_def, refBilinearOut_def]
    | succ n =>
      rw [refBilinearIn_def, refBilinearOut_def, hdot]
      simp only [Nat.succ_pos n, ↓reduceDIte, unitReference_κIn, unitReference_κOut, mul_one,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (sum_diff_robin_le_four_mul_sum_sq n fun k ↦ p (i, j, k)).trans_eq (Finset.mul_sum ..)
  rw [refBilinear_def, refBilinearStar_def, unitReference_κx, unitReference_κy, unitReference_κz,
    one_mul, one_mul, one_mul]
  linarith
/-- Upper bound `λ_max(B) ≤ 12` on `B = refMatrix Nx Ny Nz unitReference`. -/
theorem maxEigenvalue_refMatrix_unitReference_le_twelve (Nx Ny Nz : ℕ)
    [NeZero Nx] [NeZero Ny] [NeZero Nz] :
    (isSymm_refMatrix Nx Ny Nz unitReference).maxEigenvalue ≤ 12 := by
  refine (isSymm_refMatrix Nx Ny Nz unitReference).maxEigenvalue_le_of_forall_le_dotProduct fun p ↦
    (dotProduct_refMatrix_mulVec unitReference p p).trans_le
      (refBilinear_unitReference_le_twelve_mul_dotProduct p)
/-- Unit indicator vector `\mathtt{p}^*` supported on voxel `(0, 0, 0)`. -/
noncomputable def unitCornerIndicator (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Ny] [NeZero Nz] :
    GridIndex Nx Ny Nz → ℝ := Pi.single (0, 0, 0) 1
theorem unitCornerIndicator_def (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Ny] [NeZero Nz] :
    unitCornerIndicator Nx Ny Nz = Pi.single (0, 0, 0) 1 := by rfl
@[simp, grind =] theorem unitCornerIndicator_apply (Nx Ny Nz : ℕ)
    [NeZero Nx] [NeZero Ny] [NeZero Nz] (idx : GridIndex Nx Ny Nz) :
    unitCornerIndicator Nx Ny Nz idx = if idx = (0, 0, 0) then 1 else 0 := by
  rw [unitCornerIndicator_def, Pi.single_apply]
/-- Unit Euclidean norm `p^* ⬝ᵥ p^* = 1` of `unitCornerIndicator`. -/
@[simp] theorem dotProduct_unitCornerIndicator_self (Nx Ny Nz : ℕ)
    [NeZero Nx] [NeZero Ny] [NeZero Nz] :
    dotProduct (unitCornerIndicator Nx Ny Nz) (unitCornerIndicator Nx Ny Nz) = 1 := by
  rw [unitCornerIndicator_def, single_dotProduct, Pi.single_eq_same, mul_one]
private lemma sum2_eq_single_zero {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (f : Fin Nx → Fin Ny → ℝ) (h0 : ∀ i j, ¬ (i = 0 ∧ j = 0) → f i j = 0) :
    (∑ i : Fin Nx, ∑ j : Fin Ny, f i j) = f 0 0 := by
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · exact fun j _ hj ↦ h0 0 j fun h ↦ hj h.2
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · exact fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ h0 i j fun h ↦ hi h.1
  · exact fun h ↦ (h (Finset.mem_univ _)).elim
/-- Lower bound `2 ≤ a_{\mathrm{ref}}(p^*, p^*)` on the unit corner indicator `p^*`. -/
theorem two_le_refBilinear_unitReference_unitCornerIndicator (Nx Ny Nz : ℕ)
    [NeZero Nx] [NeZero Ny] [NeZero Nz] :
    2 ≤ refBilinear unitReference (unitCornerIndicator Nx Ny Nz)
      (unitCornerIndicator Nx Ny Nz) := by
  let pStar := unitCornerIndicator Nx Ny Nz
  have hstar_nn : 0 ≤ refBilinearStar unitReference pStar pStar := by
    rw [refBilinearStar_def, unitReference_κx, unitReference_κy, unitReference_κz,
      one_mul, one_mul, one_mul]
    exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hout_nn : 0 ≤ refBilinearOut unitReference pStar pStar := by
    rw [refBilinearOut_of_neZero, unitReference_κOut, mul_one]
    exact mul_nonneg zero_le_two
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hin_eq : refBilinearIn unitReference pStar pStar = 2 := by
    rw [refBilinearIn_of_neZero, unitReference_κIn, mul_one]
    have h0_eq : (⟨0, NeZero.pos Nz⟩ : Fin Nz) = 0 := rfl
    simp_rw [h0_eq]; rw [sum2_eq_single_zero (fun i j ↦ pStar (i, j, 0) * pStar (i, j, 0))]
    · simp [pStar]
    · intro i j hne
      simp [pStar, show (i, j, (0 : Fin Nz)) ≠ (0, 0, 0) from
        fun h ↦ hne ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1⟩]
  rw [refBilinear_def]
  change 2 ≤ refBilinearStar unitReference pStar pStar +
    refBilinearIn unitReference pStar pStar + refBilinearOut unitReference pStar pStar
  linarith
/-- Lower bound `2 ≤ λ_max(B)` on `B = refMatrix Nx Ny Nz unitReference`. -/
theorem two_le_maxEigenvalue_refMatrix_unitReference (Nx Ny Nz : ℕ)
    [NeZero Nx] [NeZero Ny] [NeZero Nz] :
    2 ≤ (isSymm_refMatrix Nx Ny Nz unitReference).maxEigenvalue := by
  have hray := (isSymm_refMatrix Nx Ny Nz unitReference).dotProduct_mulVec_le_maxEigenvalue_mul
    (unitCornerIndicator Nx Ny Nz)
  rw [dotProduct_refMatrix_mulVec, dotProduct_unitCornerIndicator_self, mul_one] at hray
  exact (two_le_refBilinear_unitReference_unitCornerIndicator Nx Ny Nz).trans hray
/-- Two-sided `O(1)` estimate `2 ≤ λ_max(B) ≤ 12` for `B = refMatrix Nx Ny Nz unitReference`. -/
theorem maxEigenvalue_refMatrix_unitReference_mem_Icc (Nx Ny Nz : ℕ)
    [NeZero Nx] [NeZero Ny] [NeZero Nz] :
    2 ≤ (isSymm_refMatrix Nx Ny Nz unitReference).maxEigenvalue ∧
      (isSymm_refMatrix Nx Ny Nz unitReference).maxEigenvalue ≤ 12 := by
  exact ⟨two_le_maxEigenvalue_refMatrix_unitReference Nx Ny Nz,
    maxEigenvalue_refMatrix_unitReference_le_twelve Nx Ny Nz⟩

/-! ### 3. Block-Diagonal Reduction and Decomposition `T_{0,0} = B + C` -/

/-- Endpoint boundary diagonal matrix `C = Diag(1, 0, …, 0, 1)` on `Fin Nz` (`Diag(2)` for
`Nz = 1`). -/
noncomputable def endpointDiag (Nz : ℕ) : Matrix (Fin Nz) (Fin Nz) ℝ :=
  Matrix.diagonal fun k : Fin Nz ↦
    (if k.1 = 0 then (1 : ℝ) else 0) + (if k.1 + 1 = Nz then (1 : ℝ) else 0)
theorem endpointDiag_def (Nz : ℕ) : endpointDiag Nz = Matrix.diagonal fun k : Fin Nz ↦
    (if k.1 = 0 then (1 : ℝ) else 0) + (if k.1 + 1 = Nz then (1 : ℝ) else 0) := by rfl
@[simp, grind =] theorem endpointDiag_apply (Nz : ℕ) (k l : Fin Nz) :
    endpointDiag Nz k l = if k = l then
      (if k.1 = 0 then (1 : ℝ) else 0) + (if k.1 + 1 = Nz then (1 : ℝ) else 0) else 0 := by
  rw [endpointDiag_def, diagonal_apply]
/-- `endpointDiag Nz` is symmetric. -/
theorem isSymm_endpointDiag (Nz : ℕ) : (endpointDiag Nz).IsSymm := by
  rw [endpointDiag_def]; exact isSymm_diagonal _
/-- Quadratic form `u ⬝ᵥ (endpointDiag Nz *ᵥ u) = u_0² + u_{Nz-1}²` for `Nz > 0`. -/
theorem dotProduct_endpointDiag_mulVec (Nz : ℕ) (u : Fin Nz → ℝ) :
    dotProduct u (endpointDiag Nz *ᵥ u) = if hNz : 0 < Nz then
      u ⟨0, hNz⟩ ^ 2 + u ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩ ^ 2 else 0 := by
  rw [endpointDiag_def]
  by_cases hNz : 0 < Nz
  · simp only [hNz, ↓reduceDIte, mulVec_diagonal, dotProduct]
    have hsplit : ∀ k : Fin Nz, u k * (((if k.1 = 0 then (1 : ℝ) else 0) +
          (if k.1 + 1 = Nz then (1 : ℝ) else 0)) * u k) =
        (if k.1 = 0 then u k ^ 2 else 0) + (if k.1 + 1 = Nz then u k ^ 2 else 0) :=
      fun _ ↦ by split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_eq_single ⟨0, hNz⟩]; · simp
      · intro k _ hk; simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single ⟨Nz - 1, Nat.sub_lt hNz zero_lt_one⟩]
      · exact ite_eq_left_iff.mpr fun h ↦ (h (Nat.sub_add_cancel hNz)).elim
      · intro k _ hk; simp [show k.1 + 1 ≠ Nz from fun h ↦ hk (Fin.ext (by dsimp; omega))]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · have : IsEmpty (Fin Nz) := ⟨fun k ↦ hNz (Nat.zero_lt_of_lt k.isLt)⟩; simp [hNz]
/-- `endpointDiag Nz` is positive semidefinite for every `Nz : ℕ`. -/
theorem posSemidef_endpointDiag (Nz : ℕ) : (endpointDiag Nz).PosSemidef := by
  rw [endpointDiag_def]; exact PosSemidef.diagonal fun _ ↦ by split_ifs <;> norm_num
/-- Nonnegativity `0 ≤ u ⬝ᵥ (endpointDiag Nz *ᵥ u)` of the endpoint quadratic form. -/
theorem dotProduct_endpointDiag_mulVec_nonneg (Nz : ℕ) (u : Fin Nz → ℝ) :
    0 ≤ dotProduct u (endpointDiag Nz *ᵥ u) := by
  rw [dotProduct_endpointDiag_mulVec]; split_ifs <;> positivity
/-- Exact decomposition `refFiberZMatrix Nz unitReference = poissonTridiag Nz + endpointDiag Nz`
for all `Nz : ℕ` (including `Nz = 1` as well as `Nz ≥ 2`). -/
theorem refFiberZMatrix_unitReference_eq_poissonTridiag_add_endpointDiag (Nz : ℕ) :
    refFiberZMatrix Nz unitReference = Matrix.poissonTridiag Nz + endpointDiag Nz := by
  ext i j; rw [refFiberZMatrix_def, endpointDiag_def]
  simp only [unitReference_κz, unitReference_κIn, unitReference_κOut, one_smul, mul_one,
    Matrix.add_apply, Matrix.neumannLaplacian1D_apply, Matrix.poissonTridiag_apply,
    Matrix.diagonal_apply, Fin.ext_iff]
  split_ifs <;> first | omega | ring
/-- Decomposition of every horizontal mode fiber `T_{i',j'}` under `unitReference` into horizontal
Neumann eigenvalues plus `poissonTridiag Nz + endpointDiag Nz`. -/
theorem refTridiagFiber_unitReference_eq (Nx Ny Nz : ℕ) (i' : Fin Nx) (j' : Fin Ny) :
    refTridiagFiber Nx Ny Nz unitReference i' j' =
      (Matrix.neumannLaplacian1DEig Nx i' + Matrix.neumannLaplacian1DEig Ny j') •
        (1 : Matrix (Fin Nz) (Fin Nz) ℝ) + Matrix.poissonTridiag Nz + endpointDiag Nz := by
  rw [refTridiagFiber_def, unitReference_κx, unitReference_κy, mul_one, mul_one,
    refFiberZMatrix_unitReference_eq_poissonTridiag_add_endpointDiag, add_assoc]
/-- Zero-frequency fiber identity `T_{0,0} = refFiberZMatrix Nz unitReference`. -/
@[simp] theorem refTridiagFiber_unitReference_zero_zero (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Ny] :
    refTridiagFiber Nx Ny Nz unitReference 0 0 = refFiberZMatrix Nz unitReference := by
  rw [refTridiagFiber_def, Matrix.neumannLaplacian1DEig_zero, Matrix.neumannLaplacian1DEig_zero]
  simp
/-- Exact 2D DCT block-diagonal reduction of the smallest eigenvalue:
`λ_min(refMatrix Nx Ny Nz unitReference) = λ_min(refFiberZMatrix Nz unitReference)`. -/
theorem minEigenvalue_refMatrix_unitReference_eq (Nx Ny Nz : ℕ)
    [NeZero Nx] [NeZero Ny] [NeZero Nz] :
    (isSymm_refMatrix Nx Ny Nz unitReference).minEigenvalue =
      (isSymm_refFiberZMatrix Nz unitReference).minEigenvalue := by
  let μ := (isSymm_refFiberZMatrix Nz unitReference).minEigenvalue
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ :=
      (isSymm_refFiberZMatrix Nz unitReference).exists_unit_eigenvector_minEigenvalue
    let zHat : GridIndex Nx Ny Nz → ℝ := fun idx ↦ if idx.1 = 0 ∧ idx.2.1 = 0 then v idx.2.2 else 0
    let z : GridIndex Nx Ny Nz → ℝ := orthoDCT2DEquiv.symm zHat
    have hzHat : orthoDCT2DEquiv z = zHat := orthoDCT2DEquiv.apply_symm_apply zHat
    have hfib00 : zFiber zHat 0 0 = v := by ext k; simp [zFiber_apply, zHat]
    have hfib_ne : ∀ i' : Fin Nx, ∀ j' : Fin Ny, ¬ (i' = 0 ∧ j' = 0) → zFiber zHat i' j' = 0 :=
      fun i' j' hne ↦ by ext k; simp [zFiber_apply, zHat, hne]
    have hdot_z : dotProduct z z = 1 := by
      rw [← dotProduct_orthoDCT2DEquiv z z, hzHat, ← sum_dotProduct_zFiber,
        sum2_eq_single_zero _ (fun i' j' hne ↦ by rw [hfib_ne i' j' hne, dotProduct_zero]),
        hfib00, hv1]
    have hquad_z : dotProduct z (refMatrix Nx Ny Nz unitReference *ᵥ z) = μ := by
      rw [dotProduct_refMatrix_mulVec, refBilinear_eq_sum_orthoDCT2DEquiv, hzHat,
        sum2_eq_single_zero _ (fun i' j' hne ↦ by
          rw [hfib_ne i' j' hne, mulVec_zero, dotProduct_zero]),
        hfib00, refTridiagFiber_unitReference_zero_zero, heig, dotProduct_smul,
        smul_eq_mul, hv1, mul_one]
    have hray := (isSymm_refMatrix Nx Ny Nz unitReference).minEigenvalue_mul_dotProduct_le z
    rwa [hdot_z, mul_one, hquad_z] at hray
  · refine (isSymm_refMatrix Nx Ny Nz unitReference).le_minEigenvalue_of_forall_dotProduct_le
      fun z ↦ ?_
    rw [dotProduct_refMatrix_mulVec, refBilinear_eq_sum_orthoDCT2DEquiv,
      ← dotProduct_orthoDCT2DEquiv z z, ← sum_dotProduct_zFiber, Finset.mul_sum]
    refine Finset.sum_le_sum fun i' _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j' _ ↦ ?_
    let w := zFiber (orthoDCT2DEquiv z) i' j'
    change μ * dotProduct w w ≤ dotProduct w (refTridiagFiber Nx Ny Nz unitReference i' j' *ᵥ w)
    rw [refTridiagFiber_def, unitReference_κx, unitReference_κy, mul_one, mul_one,
      add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hnn_w : 0 ≤ dotProduct w w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith [(isSymm_refFiberZMatrix Nz unitReference).minEigenvalue_mul_dotProduct_le w,
      mul_nonneg (add_nonneg (Matrix.neumannLaplacian1DEig_nonneg Nx i')
        (Matrix.neumannLaplacian1DEig_nonneg Ny j')) hnn_w]
/-- Modewise eigenvalue lower bound for every tridiagonal fiber `T_{i',j'}`:
`2 (3 - cos(i' π / Nx) - cos(j' π / Ny) - cos(π / (Nz + 1))) ≤ λ_min(T_{i',j'})`. -/
theorem minEigenvalue_refTridiagFiber_unitReference_ge (Nx Ny Nz : ℕ) [NeZero Nz]
    (i' : Fin Nx) (j' : Fin Ny) :
    2 * (3 - Real.cos ((i'.1 : ℝ) * Real.pi / (Nx : ℝ)) -
        Real.cos ((j'.1 : ℝ) * Real.pi / (Ny : ℝ)) - Real.cos (Real.pi / ((Nz : ℝ) + 1))) ≤
      (isSymm_refTridiagFiber Nx Ny Nz unitReference i' j').minEigenvalue := by
  refine
    (isSymm_refTridiagFiber Nx Ny Nz unitReference i' j').le_minEigenvalue_of_forall_dotProduct_le
      fun u ↦ ?_
  rw [refTridiagFiber_unitReference_eq, add_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hpoiss := (Matrix.isSymm_poissonTridiag Nz).minEigenvalue_mul_dotProduct_le u
  have hmin_poiss : (Matrix.isSymm_poissonTridiag Nz).minEigenvalue =
      2 - 2 * Real.cos (Real.pi / ((Nz : ℝ) + 1)) := by
    rw [Matrix.minEigenvalue_poissonTridiag Nz]
    simpa only [Matrix.poissonTridiagEig_def, Fin.val_zero, Nat.cast_zero, zero_add, one_mul] using
      Matrix.poissonTridiagEig_eq_two_sub_two_cos Nz 0
  rw [hmin_poiss] at hpoiss
  rw [Matrix.neumannLaplacian1DEig_eq_two_sub_two_cos Nx i',
    Matrix.neumannLaplacian1DEig_eq_two_sub_two_cos Ny j']
  linarith [dotProduct_endpointDiag_mulVec_nonneg Nz u]
/-- Jordan lower bound `4 / (Nz + 1)² ≤ λ_min(refFiberZMatrix Nz unitReference)` for `Nz ≥ 1`. -/
theorem four_div_add_one_sq_le_minEigenvalue_refFiberZMatrix (Nz : ℕ) [NeZero Nz] :
    4 / ((Nz : ℝ) + 1) ^ 2 ≤ (isSymm_refFiberZMatrix Nz unitReference).minEigenvalue := by
  have hmono := minEigenvalue_le_minEigenvalue_of_forall_dotProduct_le
    (Matrix.isSymm_poissonTridiag Nz) (isSymm_refFiberZMatrix Nz unitReference) fun u ↦ by
      rw [refFiberZMatrix_unitReference_eq_poissonTridiag_add_endpointDiag, add_mulVec,
        dotProduct_add]; linarith [dotProduct_endpointDiag_mulVec_nonneg Nz u]
  rw [Matrix.minEigenvalue_poissonTridiag Nz] at hmono
  let θ : ℝ := Real.pi / (2 * ((Nz : ℝ) + 1))
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp [θ]; rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have hjordan : 1 / ((Nz : ℝ) + 1) ≤ Real.sin θ := by
    have hj := Real.mul_le_sin (by dsimp [θ]; positivity) hθ_le
    have h2pi : 2 / Real.pi * θ = 1 / ((Nz : ℝ) + 1) := by
      dsimp [θ]; have : (Nz : ℝ) + 1 ≠ 0 := by positivity
      have : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
    rwa [h2pi] at hj
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ((Nz : ℝ) + 1)) hjordan 2
  refine (le_trans ?_ (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4))).trans hmono
  rw [one_div, inv_pow]; ring_nf; rfl
/-- Lower bound `1 / Nz² ≤ λ_min(B)` on `B = refMatrix Nx Ny Nz unitReference`. -/
theorem one_div_sq_le_minEigenvalue_refMatrix_unitReference (Nx Ny Nz : ℕ)
    [NeZero Nx] [NeZero Ny] [NeZero Nz] :
    (1 : ℝ) / (Nz : ℝ) ^ 2 ≤ (isSymm_refMatrix Nx Ny Nz unitReference).minEigenvalue := by
  rw [minEigenvalue_refMatrix_unitReference_eq]
  have hNz1 : (1 : ℝ) ≤ (Nz : ℝ) := by exact_mod_cast NeZero.pos Nz
  have hdiv : (1 : ℝ) / (Nz : ℝ) ^ 2 ≤ 4 / ((Nz : ℝ) + 1) ^ 2 := by
    rw [show (1 : ℝ) / (Nz : ℝ) ^ 2 = 4 / (4 * (Nz : ℝ) ^ 2) by
      have : (Nz : ℝ) ≠ 0 := by positivity
      field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  exact hdiv.trans (four_div_add_one_sq_le_minEigenvalue_refFiberZMatrix Nz)
private lemma sin_sq_le_sq (x : ℝ) : Real.sin x ^ 2 ≤ x ^ 2 := by
  rw [← sq_abs (Real.sin x), ← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
/-- Exact endpoint quadratic identity on `v⁰ = discreteSineMode Nz 0`:
`v⁰ ⬝ᵥ (C *ᵥ v⁰) = sin²(π / (Nz + 1)) + sin²(Nz π / (Nz + 1))`. -/
theorem dotProduct_endpointDiag_discreteSineMode_zero_eq (Nz : ℕ) [NeZero Nz] :
    let v0 := Matrix.discreteSineMode Nz 0
    dotProduct v0 (endpointDiag Nz *ᵥ v0) =
      Real.sin (Real.pi / ((Nz : ℝ) + 1)) ^ 2 +
        Real.sin ((Nz : ℝ) * Real.pi / ((Nz : ℝ) + 1)) ^ 2 := by
  intro v0; rw [dotProduct_endpointDiag_mulVec]; simp only [NeZero.pos Nz, ↓reduceDIte]
  dsimp only [v0]; simp only [Matrix.discreteSineMode_apply, Fin.val_zero, zero_add, mul_one]
  congr 2; · simp
  · congr 1
    exact congrArg (fun x : ℝ ↦ x * Real.pi / ((Nz : ℝ) + 1))
      (by exact_mod_cast Nat.sub_add_cancel (NeZero.pos Nz))
/-- Upper bound `v⁰ ⬝ᵥ (C *ᵥ v⁰) ≤ (4 π² / (Nz + 1)³) (v⁰ ⬝ᵥ v⁰)` on the endpoint perturbation
applied to the first discrete sine mode `v⁰`. -/
theorem dotProduct_endpointDiag_discreteSineMode_zero_le (Nz : ℕ) [NeZero Nz] :
    let v0 := Matrix.discreteSineMode Nz 0
    dotProduct v0 (endpointDiag Nz *ᵥ v0) ≤
      (4 * Real.pi ^ 2 / ((Nz : ℝ) + 1) ^ 3) * dotProduct v0 v0 := by
  intro v0
  have heq := dotProduct_endpointDiag_discreteSineMode_zero_eq Nz; dsimp only at heq
  have hsym_sin : Real.sin ((Nz : ℝ) * Real.pi / ((Nz : ℝ) + 1)) =
      Real.sin (Real.pi / ((Nz : ℝ) + 1)) := by
    rw [show (Nz : ℝ) * Real.pi / ((Nz : ℝ) + 1) = Real.pi - Real.pi / ((Nz : ℝ) + 1) by
      have : (Nz : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring, Real.sin_pi_sub]
  have hne : (Nz : ℝ) + 1 ≠ 0 := by positivity
  calc dotProduct v0 (endpointDiag Nz *ᵥ v0)
      = 2 * Real.sin (Real.pi / ((Nz : ℝ) + 1)) ^ 2 := by dsimp only [v0]; rw [heq, hsym_sin]; ring
    _ ≤ 2 * (Real.pi / ((Nz : ℝ) + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sin_sq_le_sq _) zero_le_two
    _ = (4 * Real.pi ^ 2 / ((Nz : ℝ) + 1) ^ 3) * (((Nz : ℝ) + 1) / 2) := by field_simp; ring
    _ = (4 * Real.pi ^ 2 / ((Nz : ℝ) + 1) ^ 3) * dotProduct v0 v0 := by
          dsimp only [v0]; rw [Matrix.dotProduct_discreteSineMode_self Nz 0]
/-- Corollary `v⁰ ⬝ᵥ (C *ᵥ v⁰) ≤ (4 π² / Nz³) (v⁰ ⬝ᵥ v⁰)` on the first discrete sine mode `v⁰`. -/
theorem dotProduct_endpointDiag_discreteSineMode_zero_le_cube (Nz : ℕ) [NeZero Nz] :
    let v0 := Matrix.discreteSineMode Nz 0
    dotProduct v0 (endpointDiag Nz *ᵥ v0) ≤
      (4 * Real.pi ^ 2 / (Nz : ℝ) ^ 3) * dotProduct v0 v0 := by
  intro v0
  have hNz_pos : (0 : ℝ) < (Nz : ℝ) := Nat.cast_pos.mpr (NeZero.pos Nz)
  have hdot_nn : 0 ≤ dotProduct v0 v0 := by
    dsimp only [v0]; rw [Matrix.dotProduct_discreteSineMode_self]; positivity
  exact (dotProduct_endpointDiag_discreteSineMode_zero_le Nz).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hNz_pos.le (by linarith) 3)) hdot_nn)
/-- Upper bound `λ_min(B) ≤ 3 π² / (Nz + 1)²` obtained by testing `T_{0,0} = B + C` against `v⁰`. -/
theorem minEigenvalue_refMatrix_unitReference_le_add_one_sq (Nx Ny Nz : ℕ)
    [NeZero Nx] [NeZero Ny] [NeZero Nz] :
    (isSymm_refMatrix Nx Ny Nz unitReference).minEigenvalue ≤
      3 * Real.pi ^ 2 / ((Nz : ℝ) + 1) ^ 2 := by
  rw [minEigenvalue_refMatrix_unitReference_eq]
  let v0 := Matrix.discreteSineMode Nz 0
  have hv0_pos : 0 < dotProduct v0 v0 := by
    dsimp only [v0]; rw [Matrix.dotProduct_discreteSineMode_self]; positivity
  have hpoiss : dotProduct v0 (Matrix.poissonTridiag Nz *ᵥ v0) ≤
      (Real.pi ^ 2 / ((Nz : ℝ) + 1) ^ 2) * dotProduct v0 v0 := by
    rw [Matrix.mulVec_poissonTridiag_discreteSineMode, dotProduct_smul, smul_eq_mul]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ hv0_pos.le
    calc 4 * Real.sin (Real.pi / (2 * ((Nz : ℝ) + 1))) ^ 2
        ≤ 4 * (Real.pi / (2 * ((Nz : ℝ) + 1))) ^ 2 :=
          mul_le_mul_of_nonneg_left (sin_sq_le_sq _) (by norm_num)
      _ = Real.pi ^ 2 / ((Nz : ℝ) + 1) ^ 2 := by
          have : (Nz : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
  have hend : dotProduct v0 (endpointDiag Nz *ᵥ v0) ≤
      (2 * Real.pi ^ 2 / ((Nz : ℝ) + 1) ^ 2) * dotProduct v0 v0 := by
    refine (dotProduct_endpointDiag_discreteSineMode_zero_le Nz).trans
      (mul_le_mul_of_nonneg_right ?_ hv0_pos.le)
    have hNz1 : (1 : ℝ) ≤ (Nz : ℝ) := by exact_mod_cast NeZero.pos Nz
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsub : 0 ≤ 2 * Real.pi ^ 2 * ((Nz : ℝ) + 1) ^ 2 * ((Nz : ℝ) - 1) :=
      mul_nonneg (by positivity) (by linarith)
    linarith [show 2 * Real.pi ^ 2 * ((Nz : ℝ) + 1) ^ 3 - 4 * Real.pi ^ 2 * ((Nz : ℝ) + 1) ^ 2 =
      2 * Real.pi ^ 2 * ((Nz : ℝ) + 1) ^ 2 * ((Nz : ℝ) - 1) by ring]
  have hquad_v0 : dotProduct v0 (refFiberZMatrix Nz unitReference *ᵥ v0) =
      dotProduct v0 (Matrix.poissonTridiag Nz *ᵥ v0) + dotProduct v0 (endpointDiag Nz *ᵥ v0) := by
    rw [refFiberZMatrix_unitReference_eq_poissonTridiag_add_endpointDiag, add_mulVec,
      dotProduct_add]
  have hray := (isSymm_refFiberZMatrix Nz unitReference).minEigenvalue_mul_dotProduct_le v0
  rw [hquad_v0] at hray
  exact le_of_mul_le_mul_right
    (hray.trans ((add_le_add hpoiss hend).trans_eq (by ring))) hv0_pos
/-- Upper bound `λ_min(B) ≤ 3 π² / Nz²` on `B = refMatrix Nx Ny Nz unitReference`. -/
theorem minEigenvalue_refMatrix_unitReference_le (Nx Ny Nz : ℕ)
    [NeZero Nx] [NeZero Ny] [NeZero Nz] :
    (isSymm_refMatrix Nx Ny Nz unitReference).minEigenvalue ≤ 3 * Real.pi ^ 2 / (Nz : ℝ) ^ 2 := by
  have hNz_pos : (0 : ℝ) < (Nz : ℝ) := Nat.cast_pos.mpr (NeZero.pos Nz)
  exact (minEigenvalue_refMatrix_unitReference_le_add_one_sq Nx Ny Nz).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hNz_pos.le (by linarith) 2))
/-- Two-sided `Θ((Nz)⁻²)` estimate `1 / Nz² ≤ λ_min(B) ≤ 3 π² / Nz²` for
`B = refMatrix Nx Ny Nz unitReference`. -/
theorem minEigenvalue_refMatrix_unitReference_mem_Icc (Nx Ny Nz : ℕ)
    [NeZero Nx] [NeZero Ny] [NeZero Nz] :
    (1 : ℝ) / (Nz : ℝ) ^ 2 ≤ (isSymm_refMatrix Nx Ny Nz unitReference).minEigenvalue ∧
      (isSymm_refMatrix Nx Ny Nz unitReference).minEigenvalue ≤
        3 * Real.pi ^ 2 / (Nz : ℝ) ^ 2 := by
  exact ⟨one_div_sq_le_minEigenvalue_refMatrix_unitReference Nx Ny Nz,
    minEigenvalue_refMatrix_unitReference_le Nx Ny Nz⟩

/-! ### 4. Two-Sided Condition Number Bounds -/

/-- Universal lower constant `C₁ = 2 / (3 π²)` for the TPFA condition-number estimate. -/
noncomputable def condLowerConst : ℝ := 2 / (3 * Real.pi ^ 2)
theorem condLowerConst_def : condLowerConst = 2 / (3 * Real.pi ^ 2) := by rfl
theorem condLowerConst_pos : 0 < condLowerConst := by rw [condLowerConst_def]; positivity
/-- Universal upper constant `C₂ = 12` for the TPFA condition-number estimate. -/
def condUpperConst : ℝ := 12
theorem condUpperConst_def : condUpperConst = 12 := by rfl
theorem condUpperConst_pos : 0 < condUpperConst := by rw [condUpperConst_def]; norm_num
/-- Two-sided spectral condition-number estimate for `B = refMatrix Nx Ny Nz unitReference`:
`(2 / (3 π²)) Nz² ≤ κ₂(B) ≤ 12 Nz²`. -/
theorem spectralCond_refMatrix_unitReference_bounds (Nx Ny Nz : ℕ)
    [NeZero Nx] [NeZero Ny] [NeZero Nz] :
    condLowerConst * (Nz : ℝ) ^ 2 ≤
        (posDef_refMatrix Nx Ny Nz isPositive_unitReference).spectralCond ∧
      (posDef_refMatrix Nx Ny Nz isPositive_unitReference).spectralCond ≤
        condUpperConst * (Nz : ℝ) ^ 2 := by
  let hB := posDef_refMatrix Nx Ny Nz isPositive_unitReference
  have hsym : hB.isHermitian.isSymm = isSymm_refMatrix Nx Ny Nz unitReference := rfl
  have hmax := maxEigenvalue_refMatrix_unitReference_mem_Icc Nx Ny Nz
  have hmin := minEigenvalue_refMatrix_unitReference_mem_Icc Nx Ny Nz
  have hNz_ne : (Nz : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos Nz)).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [PosDef.spectralCond_def, hsym]
  exact ⟨(by rw [condLowerConst_def]; field_simp :
      condLowerConst * (Nz : ℝ) ^ 2 = 2 / (3 * Real.pi ^ 2 / (Nz : ℝ) ^ 2)).trans_le
      (div_le_div₀ hB.maxEigenvalue_pos.le hmax.1 hB.isSymm_minEigenvalue_pos hmin.2),
    (div_le_div₀ (by norm_num) hmax.2 (by positivity) hmin.1).trans_eq
      (by rw [condUpperConst_def]; field_simp)⟩
/-- Explicit two-sided spectral condition-number estimate on `(posDef_tpfaMatrix ...).spectralCond`:
if `K' ≤ κx idx, κy idx, κz idx ≤ K''` with `0 < K'`, then
`(2 / (3 π²)) (K' / K'') Nz² ≤ κ₂(A) ≤ 12 (K'' / K') Nz²`. -/
theorem prop_cond_explicit {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {K' K'' : ℝ} (hK' : 0 < K') {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκ : ∀ idx, κx idx ∈ Set.Icc K' K'' ∧ κy idx ∈ Set.Icc K' K'' ∧ κz idx ∈ Set.Icc K' K'') :
    let hA := posDef_tpfaMatrix (fun idx ↦ hK'.trans_le (hκ idx).1.1)
      (fun idx ↦ hK'.trans_le (hκ idx).2.1.1) (fun idx ↦ hK'.trans_le (hκ idx).2.2.1)
    condLowerConst * (K' / K'') * (Nz : ℝ) ^ 2 ≤ hA.spectralCond ∧
      hA.spectralCond ≤ condUpperConst * (K'' / K') * (Nz : ℝ) ^ 2 := by
  intro hA
  have hK'' : 0 < K'' := hK'.trans_le ((hκ (0, 0, 0)).1.1.trans (hκ (0, 0, 0)).1.2)
  have hsand := spectralCond_tpfaMatrix_sandwich_unitReference hK' hκ
  have hB := spectralCond_refMatrix_unitReference_bounds Nx Ny Nz
  exact ⟨(by ring : condLowerConst * (K' / K'') * (Nz : ℝ) ^ 2 =
      (K' / K'') * (condLowerConst * (Nz : ℝ) ^ 2)).trans_le
      ((mul_le_mul_of_nonneg_left hB.1 (div_nonneg hK'.le hK''.le)).trans hsand.1),
    hsand.2.trans ((mul_le_mul_of_nonneg_left hB.2 (div_nonneg hK''.le hK'.le)).trans_eq
      (by ring))⟩
/-- Explicit two-sided Euclidean operator condition-number estimate on `Matrix.l2CondNumber`:
`(2 / (3 π²)) (K' / K'') Nz² ≤ (tpfaMatrix κx κy κz).l2CondNumber ≤ 12 (K'' / K') Nz²`. -/
theorem prop_cond_l2CondNumber {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {K' K'' : ℝ} (hK' : 0 < K') {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκ : ∀ idx, κx idx ∈ Set.Icc K' K'' ∧ κy idx ∈ Set.Icc K' K'' ∧ κz idx ∈ Set.Icc K' K'') :
    condLowerConst * (K' / K'') * (Nz : ℝ) ^ 2 ≤ (tpfaMatrix κx κy κz).l2CondNumber ∧
      (tpfaMatrix κx κy κz).l2CondNumber ≤ condUpperConst * (K'' / K') * (Nz : ℝ) ^ 2 := by
  let hA := posDef_tpfaMatrix (fun idx ↦ hK'.trans_le (hκ idx).1.1)
    (fun idx ↦ hK'.trans_le (hκ idx).2.1.1) (fun idx ↦ hK'.trans_le (hκ idx).2.2.1)
  rw [← spectralCond_eq_l2CondNumber hA]; exact prop_cond_explicit hK' hκ
/-- Explicit two-sided unpreconditioned condition-number estimate on `precondCondNumber 1`:
`(2 / (3 π²)) (K' / K'') Nz² ≤ precondCondNumber 1 (tpfaMatrix κx κy κz) ≤ 12 (K'' / K') Nz²`. -/
theorem prop_cond_precondCondNumber_one {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {K' K'' : ℝ} (hK' : 0 < K') {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκ : ∀ idx, κx idx ∈ Set.Icc K' K'' ∧ κy idx ∈ Set.Icc K' K'' ∧ κz idx ∈ Set.Icc K' K'') :
    condLowerConst * (K' / K'') * (Nz : ℝ) ^ 2 ≤ precondCondNumber 1 (tpfaMatrix κx κy κz) ∧
      precondCondNumber 1 (tpfaMatrix κx κy κz) ≤ condUpperConst * (K'' / K') * (Nz : ℝ) ^ 2 := by
  let hA := posDef_tpfaMatrix (fun idx ↦ hK'.trans_le (hκ idx).1.1)
    (fun idx ↦ hK'.trans_le (hκ idx).2.1.1) (fun idx ↦ hK'.trans_le (hκ idx).2.2.1)
  rw [precondCondNumber_one_left hA]; exact prop_cond_explicit hK' hκ
/-- Universal-constant two-sided condition-number estimate: there exist mesh- and
coefficient-independent constants `C₁, C₂ > 0` such that for all positive grid dimensions
`Nx, Ny, Nz` and all conductivity profiles bounded in `[K', K'']` (`0 < K'`),
`C₁ (K' / K'') Nz² ≤ (tpfaMatrix κx κy κz).l2CondNumber ≤ C₂ (K'' / K') Nz²`. -/
theorem prop_cond :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
      {K' K'' : ℝ} (_ : 0 < K') {κx κy κz : GridIndex Nx Ny Nz → ℝ}
      (_ : ∀ idx, κx idx ∈ Set.Icc K' K'' ∧ κy idx ∈ Set.Icc K' K'' ∧ κz idx ∈ Set.Icc K' K''),
      C₁ * (K' / K'') * (Nz : ℝ) ^ 2 ≤ (tpfaMatrix κx κy κz).l2CondNumber ∧
        (tpfaMatrix κx κy κz).l2CondNumber ≤ C₂ * (K'' / K') * (Nz : ℝ) ^ 2 := by
  exact ⟨condLowerConst, condLowerConst_pos, condUpperConst, condUpperConst_pos,
    fun {_ _ _} _ _ _ {_ _} hK' {_ _ _} hκ ↦ prop_cond_l2CondNumber hK' hκ⟩
/-- Concrete non-vacuity witness on a spatially heterogeneous `2 × 2 × 2` voxel grid with
anisotropic conductivities in `[1, 2]`. -/
theorem prop_cond_heterogeneous_twoByTwoByTwo_witness :
    let κx : GridIndex 2 2 2 → ℝ := fun idx ↦ if idx.1.1 = 0 then 1 else 2
    let κy : GridIndex 2 2 2 → ℝ := fun idx ↦ if idx.2.1.1 = 0 then 1 else 3 / 2
    let κz : GridIndex 2 2 2 → ℝ := fun idx ↦ if idx.2.2.1 = 0 then 1 else 2
    (∀ idx, κx idx ∈ Set.Icc (1 : ℝ) 2 ∧ κy idx ∈ Set.Icc (1 : ℝ) 2 ∧
      κz idx ∈ Set.Icc (1 : ℝ) 2) ∧
      2 * condLowerConst ≤ (tpfaMatrix κx κy κz).l2CondNumber ∧
      (tpfaMatrix κx κy κz).l2CondNumber ≤ 96 := by
  intro κx κy κz
  have hκ : ∀ idx, κx idx ∈ Set.Icc (1 : ℝ) 2 ∧ κy idx ∈ Set.Icc (1 : ℝ) 2 ∧
      κz idx ∈ Set.Icc (1 : ℝ) 2 := fun idx ↦ by
    dsimp [κx, κy, κz]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> constructor <;> norm_num
  have hb := prop_cond_l2CondNumber (Nx := 2) (Ny := 2) (Nz := 2) zero_lt_one hκ
  rw [condUpperConst_def] at hb
  exact ⟨hκ, by linarith [hb.1], by norm_num at hb; exact hb.2⟩

end Papers.arxiv_2404_02433
