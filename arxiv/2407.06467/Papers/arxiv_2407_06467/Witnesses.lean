module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningchen Ying, Kwunlun Chu, Shingyu Leung,
   "A Constrained Least-Squares Ghost Sample Points (CLS-GSP) Method for Differential Operators
   on Point Clouds", arXiv:2407.06467, https://arxiv.org/abs/2407.06467. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06467.Consistency

/-!
# Concrete 2D Intended-Domain Inhabitation Witnesses for CLS-GSP

This module constructs an explicit 2D scattered point cloud `witnessSamples2D` ($n = 7$) and
ghost point configuration `witnessGhosts2D` ($d = 2$) with quadratic polynomial basis ($k = 2$,
$l = 5$) and Inverse Quadratic kernel `iqProfile`, and verifies that:

1. The $7 \times 7$ sample block `[Ψ  P]` has full column rank (`injective_mulVec_witnessB`).
2. The $12 \times 7$ saddle-point matrix `clsSaddleMatrix` has full column rank
   (`injective_mulVec_witnessSaddle`).
3. `clsLaplacianApprox` reproduces `Δ(x² + y²) = 4` exactly (`clsLaplacianApprox_witness_sq`).
4. Both Repaired Lemma 3.2 (`witness_scaled_weights_isBigO`) and Repaired Theorem 3.1
   (`witness_scaled_consistency`) are jointly inhabited on this non-degenerate 2D configuration.

## Main declarations

* `witnessSamples2D`, `witnessGhosts2D`, `witnessMonomialList`, `witnessMonomialEquiv`,
  `witnessColEquiv`: 2D witness configuration and monomial ordering.
* `injective_mulVec_witnessB`, `injective_mulVec_witnessSaddle`: full column rank of `[Ψ  P]`
  and `clsSaddleMatrix`.
* `clsLaplacianApprox_witness_sq`: exact quadratic Laplacian reproduction on the witness.
* `witness_scaled_weights_isBigO`, `witness_scaled_consistency`: joint intended-domain
  non-vacuity theorems for Repaired Lemma 3.2 and Repaired Theorem 3.1.

## Source correspondence

`yinchuleu24_NoFormat.tex`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2407_06467

/-! ### Concrete 2D Intended-Domain Inhabitation Witness (`D = 2, k = 2, d = 2, n = 7`) -/

section Witness2D

/-- Explicit 7-point rational sample configuration in $\mathbb{R}^2$. -/
noncomputable def witnessSamples2D : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[0, -1], !₂[1, 1], !₂[2, 0], !₂[0, 2]]

/-- Definitional formula for `witnessSamples2D`. -/
theorem witnessSamples2D_def : witnessSamples2D =
    ![!₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[0, -1], !₂[1, 1], !₂[2, 0], !₂[0, 2]] := by rfl

/-- Explicit 2-point rational ghost configuration in $\mathbb{R}^2$. -/
noncomputable def witnessGhosts2D : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[0, 1]]

/-- Definitional formula for `witnessGhosts2D`. -/
theorem witnessGhosts2D_def : witnessGhosts2D = ![!₂[1, 0], !₂[0, 1]] := by rfl

/-- Explicit enumeration of the 5 non-constant 2D monomials of degree at most `2`:
$x, y, x^2, xy, y^2$. -/
def witnessMonomialList : Fin 5 → NonconstMonomial 2 2 :=
  ![⟨⟨![1, 0], by decide⟩, by decide⟩, ⟨⟨![0, 1], by decide⟩, by decide⟩,
    ⟨⟨![2, 0], by decide⟩, by decide⟩, ⟨⟨![1, 1], by decide⟩, by decide⟩,
    ⟨⟨![0, 2], by decide⟩, by decide⟩]

/-- Definitional formula for `witnessMonomialList`. -/
theorem witnessMonomialList_def : witnessMonomialList =
    ![⟨⟨![1, 0], by decide⟩, by decide⟩, ⟨⟨![0, 1], by decide⟩, by decide⟩,
      ⟨⟨![2, 0], by decide⟩, by decide⟩, ⟨⟨![1, 1], by decide⟩, by decide⟩,
      ⟨⟨![0, 2], by decide⟩, by decide⟩] := by rfl

/-- Exponent tuple for the third witness monomial $x^2$. -/
theorem witnessMonomialList_two_val : (witnessMonomialList 2).1.1 = ![2, 0] := by rfl

/-- Bijection between `Fin 5` and `NonconstMonomial 2 2`. -/
noncomputable def witnessMonomialEquiv : Fin 5 ≃ NonconstMonomial 2 2 :=
  Equiv.ofBijective witnessMonomialList ((Fintype.bijective_iff_injective_and_card
    witnessMonomialList).mpr ⟨by decide, by rw [Fintype.card_fin, card_nonconstMonomial_two_two]⟩)

/-- Bijection between `Fin 2 ⊕ NonconstMonomial 2 2` and `Fin 7`. -/
noncomputable def witnessColEquiv : Fin 2 ⊕ NonconstMonomial 2 2 ≃ Fin 7 :=
  (Equiv.sumCongr (Equiv.refl (Fin 2)) witnessMonomialEquiv.symm).trans finSumFinEquiv

private def witnessB_Z : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
  ![![15,-5,30,0,30,0,0],![-5,15,0,30,0,0,30],![-9,-5,-30,0,30,0,0],![-5,-9,0,-30,0,0,30],
    ![0,0,30,30,30,30,30],![0,-10,60,0,120,0,0],![-10,0,0,60,0,0,120]]

private def witnessB_Z_inv : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
  ![![1620,450,540,150,0,-540,-150],![450,1620,150,540,0,-150,-540],![-349,-180,-515,-60,0,216,60],
    ![-180,-349,-60,-515,0,60,216],![212,225,270,75,0,29,-75],![92,92,230,230,598,-230,-230],
    ![225,212,75,270,0,-75,29]]

private def witnessB_Q : Matrix (Fin 7) (Fin 7) ℚ :=
  (30 : ℚ)⁻¹ • (Int.castRingHom ℚ).mapMatrix witnessB_Z

private lemma norm_sub_sq_fin_two (a b c d : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[c, d]‖ ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fin_two (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma witnessColEquiv_symm_inl (m : Fin 2) :
    witnessColEquiv.symm (Fin.castAdd 5 m) = Sum.inl m := by
  rw [witnessColEquiv.symm_apply_eq]; dsimp [witnessColEquiv]
  rw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, finSumFinEquiv_apply_left]

private lemma witnessColEquiv_symm_inr (m : Fin 5) :
    witnessColEquiv.symm (Fin.natAdd 2 m) = Sum.inr (witnessMonomialList m) := by
  have h : witnessMonomialList m = witnessMonomialEquiv m := rfl
  rw [witnessColEquiv.symm_apply_eq, h]; dsimp [witnessColEquiv]
  rw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply, finSumFinEquiv_apply_right]

private lemma witnessB_submatrix_eq :
    (Matrix.fromCols (clsPsiMatrix iqProfile 1 witnessSamples2D witnessGhosts2D)
      (clsPolyMatrix 2 2 witnessSamples2D)).submatrix id witnessColEquiv.symm =
      (algebraMap ℚ ℝ).mapMatrix witnessB_Q := by
  ext i (j : Fin (2 + 5)); refine Fin.addCases (fun m ↦ ?_) (fun m ↦ ?_) j
  · simp only [Matrix.submatrix_apply, id_eq, witnessColEquiv_symm_inl,
      Matrix.fromCols_apply_inl, clsPsiMatrix_apply]
    fin_cases i <;> fin_cases m <;>
      simp [witnessB_Q, witnessB_Z, witnessSamples2D, witnessGhosts2D, clsGspBasis_def,
        radialSqKernel_def, iqProfile_def, norm_sub_sq_fin_two, norm_sq_fin_two] <;> norm_num
  · simp only [Matrix.submatrix_apply, id_eq, witnessColEquiv_symm_inr,
      Matrix.fromCols_apply_inr, clsPolyMatrix_apply]
    fin_cases i <;> fin_cases m <;>
      simp [witnessB_Q, witnessB_Z, witnessSamples2D, witnessMonomialList,
        RadialBasis.euclideanMonomial_def] <;> norm_num

/-- **Full column rank of the $7 \times 7$ CLS-GSP block `[Ψ  P]`** on `witnessSamples2D` and
`witnessGhosts2D`. -/
theorem injective_mulVec_witnessB :
    Function.Injective
      (Matrix.fromCols (clsPsiMatrix iqProfile 1 witnessSamples2D witnessGhosts2D)
        (clsPolyMatrix 2 2 witnessSamples2D)).mulVec := by
  let B := Matrix.fromCols (clsPsiMatrix iqProfile 1 witnessSamples2D witnessGhosts2D)
    (clsPolyMatrix 2 2 witnessSamples2D)
  change Function.Injective B.mulVec
  have hmulZ : witnessB_Z_inv * witnessB_Z = (17940 : ℤ) • 1 := by decide
  have hdet_prodZ : witnessB_Z_inv.det * witnessB_Z.det = (17940 : ℤ) ^ 7 := by
    rw [← Matrix.det_mul, hmulZ, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hdetZ : witnessB_Z.det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdet_prodZ; exact absurd hdet_prodZ.symm (by decide)
  have hdet_eq : (30 : ℚ) ^ 7 * witnessB_Q.det = (witnessB_Z.det : ℚ) := by
    have hd := congrArg Matrix.det (Matrix.ext fun i j ↦ by simp [witnessB_Q] :
      (30 : ℚ) • witnessB_Q = (Int.castRingHom ℚ).mapMatrix witnessB_Z)
    rwa [Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det] at hd
  have hdetQ : witnessB_Q.det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdet_eq; exact absurd hdet_eq.symm (Int.cast_ne_zero.mpr hdetZ)
  have hdetR : (B.submatrix id witnessColEquiv.symm).det ≠ 0 := by
    rw [witnessB_submatrix_eq, ← RingHom.map_det]; exact (map_ne_zero (algebraMap ℚ ℝ)).mpr hdetQ
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdetR))
  intro v₁ v₂ hv
  have hv' : B.submatrix id witnessColEquiv.symm *ᵥ (v₁ ∘ witnessColEquiv.symm) =
      B.submatrix id witnessColEquiv.symm *ᵥ (v₂ ∘ witnessColEquiv.symm) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    rw [Equiv.sum_comp witnessColEquiv.symm (fun j ↦ _ * v₁ j),
      Equiv.sum_comp witnessColEquiv.symm (fun j ↦ _ * v₂ j)]; exact congrFun hv i
  ext k; simpa using congrFun (hinj hv') (witnessColEquiv k)

/-- **Full column rank of the $12 \times 7$ CLS-GSP saddle matrix** on `witnessSamples2D` and
`witnessGhosts2D`. -/
theorem injective_mulVec_witnessSaddle :
    Function.Injective
      (clsSaddleMatrix iqProfile 1 2 witnessSamples2D witnessGhosts2D).mulVec :=
  injective_mulVec_clsSaddleMatrix_of_fromCols injective_mulVec_witnessB

private lemma laplacian_euclideanMonomial_two_two (m : Fin 5) :
    Δ (RadialBasis.euclideanMonomial 2 (witnessMonomialList m).1.1) 0 =
      if m = 2 ∨ m = 4 then 2 else 0 := by
  have h := laplacian_euclideanMonomial_two_two_basis
  rcases m with ⟨m, hm⟩
  interval_cases m <;> dsimp [witnessMonomialList]
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

/-- **Exact quadratic Laplacian reproduction on the 2D witness**:
`clsLaplacianApprox iqProfile 1 2 witnessSamples2D witnessGhosts2D` evaluates `Δ(x² + y²)`
to `4`. -/
theorem clsLaplacianApprox_witness_sq :
    clsLaplacianApprox iqProfile 1 2 witnessSamples2D witnessGhosts2D
      (fun z ↦ (z 0) ^ 2 + (z 1) ^ 2) = 4 := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0) ^ 2 + (z 1) ^ 2
  let μ₀ : NonconstMonomial 2 2 → ℝ :=
    fun α ↦ if witnessMonomialEquiv.symm α = 2 ∨ witnessMonomialEquiv.symm α = 4 then 1 else 0
  have hpoly : ∀ z : EuclideanSpace ℝ (Fin 2),
      ∑ α : NonconstMonomial 2 2, μ₀ α * RadialBasis.euclideanMonomial 2 α.1.1 z = u z := fun z ↦ by
    rw [← Equiv.sum_comp witnessMonomialEquiv]; simp only [μ₀, Equiv.symm_apply_apply]
    rw [Fin.sum_univ_five]
    simp [witnessMonomialEquiv, witnessMonomialList, RadialBasis.euclideanMonomial_def, u]
  let M := clsSaddleMatrix iqProfile 1 2 witnessSamples2D witnessGhosts2D
  have hM_mul : M *ᵥ Sum.elim (0 : Fin 2 → ℝ) μ₀ =
      Sum.elim (fun i ↦ u (witnessSamples2D i) - u 0) (0 : NonconstMonomial 2 2 → ℝ) := by
    ext k; cases k with
    | inl i =>
      dsimp [M]
      rw [clsSaddleMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
      simp only [Matrix.mulVec, dotProduct, clsPolyMatrix_apply]
      simp_rw [mul_comm _ (μ₀ _)]; exact (hpoly (witnessSamples2D i)).trans (by simp [u])
    | inr α => simp [M, clsSaddleMatrix_def, Matrix.mulVec, dotProduct]
  have hcoeffs : clsCoeffs iqProfile 1 2 witnessSamples2D witnessGhosts2D u =
      Sum.elim (0 : Fin 2 → ℝ) μ₀ := by
    rw [clsCoeffs_def, ← hM_mul]; exact injective_mulVec_witnessSaddle (by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self])
  let Lψ : Fin 2 → ℝ := fun m ↦ Δ (clsGspBasis iqProfile 1 (witnessGhosts2D m)) 0
  let LP : NonconstMonomial 2 2 → ℝ := fun α ↦ Δ (RadialBasis.euclideanMonomial 2 α.1.1) 0
  rw [clsLaplacianApprox_def]
  simp only [clsLaplacianWeightsA_def]
  rw [← clsOperatorApprox_eq_sum_weights (u := u), clsOperatorApprox_def, hcoeffs]
  simp only [Sum.elim_inl, Sum.elim_inr]; rw [← Equiv.sum_comp witnessMonomialEquiv]
  simp only [μ₀, Equiv.symm_apply_apply, witnessMonomialEquiv]
  rw [Fin.sum_univ_five]; simp [laplacian_euclideanMonomial_two_two]; norm_num

/-- **Non-vacuity of Repaired Lemma 3.2 on the 2D witness**:
on `witnessSamples2D` ($n = 7$) and `witnessGhosts2D` ($d = 2$) with degree $k = 2$ ($l = 5$) and
Inverse Quadratic kernel `iqProfile`, the scaled CLS-GSP weights satisfy `‖w(h)‖ = O(h⁻²)`. -/
theorem witness_scaled_weights_isBigO :
    ∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      ∀ s : Fin 7 ⊕ NonconstMonomial 2 2,
        |clsLaplacianWeights iqProfile (1 / h ^ 2) 2
          (fun i ↦ h • witnessSamples2D i) (fun m ↦ h • witnessGhosts2D m) s| ≤
          C * (h⁻¹) ^ 2 :=
  clsLaplacianWeights_scaled_isBigO contDiffOn_iqProfile zero_le_one 2
    witnessSamples2D witnessGhosts2D injective_mulVec_witnessB

/-- **Non-vacuity of Repaired Theorem 3.1 on the 2D witness**:
for every $u : \mathbb{R}^2 \to \mathbb{R}$ that is $C^3$ around `0`, the scaled CLS-GSP
Laplacian on `witnessSamples2D` and `witnessGhosts2D` converges to `Δ u 0` at order
$2 - 1 = 1$ as $h \to 0^+$. -/
theorem witness_scaled_consistency {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiffAt ℝ 3 u 0) :
    IsConsistentOfOrder
      (fun h ↦ clsLaplacianApprox iqProfile (1 / h ^ 2) 2
        (fun i ↦ h • witnessSamples2D i) (fun m ↦ h • witnessGhosts2D m) u)
      (Δ u 0) (2 - 1) :=
  isConsistentOfOrder_clsLaplacianApprox_scaled (by decide) contDiffOn_iqProfile zero_le_one
    witnessSamples2D witnessGhosts2D injective_mulVec_witnessB hu

end Witness2D

end Papers.arxiv_2407_06467
