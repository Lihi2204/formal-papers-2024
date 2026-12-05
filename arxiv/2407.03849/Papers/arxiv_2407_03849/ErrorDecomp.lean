module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bucci, Behnam Hashemi, "A
   sequential multilinear Nystr\"om algorithm for streaming low-rank approximation of tensors in
   Tucker format", arXiv:2407.03849 (v2), https://arxiv.org/abs/2407.03849v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03849.Streaming

/-!
# SMLN Kronecker Spectral Norm, QR Reduction, and Equation (4) Error Decomposition

This module formalizes the structural and norm-decomposition preliminaries for Section 5
(`Analysis of SMLN`, proof of Theorem 1 `\label{thm: deterministic_theorem}`,
`accepted_paper.tex` lines 340–365) of Bucci and Hashemi (`arXiv:2407.03849v2`) inside
`namespace Papers.arxiv_2407_03849`:

1. **Multi-mode Kronecker spectral norm submultiplicativity (`spectralNorm_modeKronOp_le`)**:
   - Proves `spectralNorm (modeKronOp B) ≤ ∏ j : ι, spectralNorm (B j)` for any finite family of
     real rectangular matrices `B` via the `C*`-identity `(modeKronOp B)ᵀ * modeKronOp B =
     modeKronOp (fun j ↦ (B j)ᵀ * B j)` and single-mode square Kronecker induction.
2. **Column-space QR reduction of `smlnFactor` and `smlnModeProj`
   (`smlnFactor_and_proj_eq_of_qr`)**:
   - When `Ω_k = A_k (I ⊗ Y_{⊗_{< k}}) X_k = Q_k R_k` with `Q_k` having orthonormal columns and
     `Ψ_k = Y_kᵀ Ω_k` having full column rank (`Function.Injective (smlnPsi A X Y k).mulVec`),
     proves that `Y_kᵀ Q_k` has full column rank, `R_k` is invertible,
     `Ω_k Ψ_k⁺ = Q_k (Y_kᵀ Q_k)⁺`, `P_k = Q_k (Y_kᵀ Q_k)⁺ Y_kᵀ`, and
     `‖Ω_k Ψ_k⁺‖_2 = ‖Q_k (Y_kᵀ Q_k)⁺‖_2 = ‖(Y_kᵀ Q_k)⁺‖_2`.
3. **Equation (4): Telescoping and matricization error decomposition
   (`\label{eq: sum_and_substract}`, `accepted_paper.tex` line 356)**:
   - Proves `‖A - Â‖_F ≤ ∑_{k=1}^d ‖A ×_{i=1}^{k-1} P_i - A ×_{i=1}^k P_i‖_F =
     ∑_{k=1}^d ‖A_k (I ⊗ P_{⊗_{< k}}ᵀ) - P_k A_k (I ⊗ P_{⊗_{< k}}ᵀ)‖_F`.
-/

public section

namespace Papers.arxiv_2407_03849

open Matrix
open scoped BigOperators InnerProductSpace Kronecker Matrix

/-! ### 1. Spectral Norm Submultiplicativity of Multi-Mode Kronecker Products -/

section KroneckerSpectralNorm

private lemma spectralNorm_one_le_one {α : Type*} [Fintype α] [DecidableEq α] :
    spectralNorm (1 : Matrix α α ℝ) ≤ 1 :=
  (isOrthonormalCols_one (n := α) (R := ℝ)).spectralNorm_le_one

private lemma spectralNorm_modeKronOp_singleModeEndo_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ j, Fintype (Θ j)] [∀ j, DecidableEq (Θ j)]
    (k : ι) (M : Matrix (Θ k) (Θ k) ℝ) :
    spectralNorm (modeKronOp (singleModeEndo k M)) ≤ spectralNorm M := by
  refine (spectralNorm_le_iff (spectralNorm_nonneg M)).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (spectralNorm_nonneg M) (norm_nonneg x))).mp ?_
  let e : ((j : ι) → Θ j) ≃ Θ k × ((j : {j : ι // j ≠ k}) → Θ j.1) := Equiv.piSplitAt k Θ
  have hvec : ∀ i : (j : ι) → Θ j,
      ((modeKronOp (singleModeEndo k M)).toEuclideanLin x).ofLp i =
        modeEndo k M x.ofLp i := fun i ↦ by
    change (modeKronOp (singleModeEndo k M) *ᵥ x.ofLp) i = modeEndo k M x.ofLp i
    rw [modeKronOp_mulVec, modeEndo_def]
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  simp_rw [hvec, Real.norm_eq_abs, sq_abs]
  rw [← e.symm.sum_comp, ← e.symm.sum_comp, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun rest _ ↦ ?_
  let v : EuclideanSpace ℝ (Θ k) :=
    WithLp.toLp 2 (fun b : Θ k ↦ x.ofLp (e.symm (b, rest)))
  have hv_norm : ‖v‖ ^ 2 = ∑ b : Θ k, x.ofLp (e.symm (b, rest)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [v, Real.norm_eq_abs, sq_abs]
  have hMv_norm : ‖M.toEuclideanLin v‖ ^ 2 =
      ∑ a : Θ k, modeEndo k M x.ofLp (e.symm (a, rest)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, modeEndo_apply]
    have hcoord : (M.toEuclideanLin v).ofLp a =
        ∑ b : Θ k, M a b * x.ofLp (Function.update (e.symm (a, rest)) k b) := by
      change (M *ᵥ v.ofLp) a = _
      simp only [mulVec, dotProduct, v]
      refine Finset.sum_congr rfl fun b _ ↦ congr_arg (M a b * x.ofLp ·) (funext fun j ↦ ?_)
      by_cases hjk : j = k
      · subst hjk; simp [e]
      · simp [e, hjk]
    have hak : e.symm (a, rest) k = a := by simp [e]
    rw [hcoord, hak]
  rw [← hv_norm, ← hMv_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_spectralNorm M v) 2

private def partialSquareKron {ι : Type*} [DecidableEq ι] {Θ : ι → Type*}
    [∀ j, DecidableEq (Θ j)] (S : (j : ι) → Matrix (Θ j) (Θ j) ℝ)
    (s : Finset ι) (j : ι) : Matrix (Θ j) (Θ j) ℝ :=
  if j ∈ s then S j else 1

private lemma spectralNorm_modeKronOp_partialSquareKron_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ j, Fintype (Θ j)] [∀ j, DecidableEq (Θ j)]
    (S : (j : ι) → Matrix (Θ j) (Θ j) ℝ) (s : Finset ι) :
    spectralNorm (modeKronOp (partialSquareKron S s)) ≤ ∏ j ∈ s, spectralNorm (S j) := by
  induction s using Finset.cons_induction with
  | empty =>
    have hemp : partialSquareKron S ∅ = fun j ↦ (1 : Matrix (Θ j) (Θ j) ℝ) := by
      ext j a b; simp [partialSquareKron]
    rw [hemp, modeKronOp_one, Finset.prod_empty]
    exact spectralNorm_one_le_one
  | cons k s hks ih =>
    have hcons : partialSquareKron S (Finset.cons k s hks) =
        fun j ↦ singleModeEndo k (S k) j * partialSquareKron S s j := by
      ext j a b
      by_cases hjk : j = k
      · subst hjk
        simp [partialSquareKron, hks]
      · simp [partialSquareKron, hjk]
    rw [hcons, ← modeKronOp_mul, Finset.prod_cons]
    calc spectralNorm (modeKronOp (singleModeEndo k (S k)) *
            modeKronOp (partialSquareKron S s))
        ≤ spectralNorm (modeKronOp (singleModeEndo k (S k))) *
            spectralNorm (modeKronOp (partialSquareKron S s)) := spectralNorm_mul_le _ _
      _ ≤ spectralNorm (S k) * ∏ j ∈ s, spectralNorm (S j) :=
          mul_le_mul (spectralNorm_modeKronOp_singleModeEndo_le k (S k)) ih
            (spectralNorm_nonneg _) (spectralNorm_nonneg _)

/-- **Spectral norm submultiplicativity for `Matrix.modeKronOp`**: for any finite family of real
matrices `B : (j : ι) → Matrix (Ω j) (Θ j) ℝ`,
`spectralNorm (modeKronOp B) ≤ ∏ j : ι, spectralNorm (B j)`. -/
theorem spectralNorm_modeKronOp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω Θ : ι → Type*} [∀ j, Fintype (Ω j)] [∀ j, Fintype (Θ j)] [∀ j, DecidableEq (Θ j)]
    (B : (j : ι) → Matrix (Ω j) (Θ j) ℝ) :
    spectralNorm (modeKronOp B) ≤ ∏ j : ι, spectralNorm (B j) := by
  refine (sq_le_sq₀ (spectralNorm_nonneg _)
    (Finset.prod_nonneg fun j _ ↦ spectralNorm_nonneg (B j))).mp ?_
  rw [← spectralNorm_transpose_mul_self, modeKronOp_transpose, modeKronOp_mul,
    ← Finset.prod_pow]
  let S : (j : ι) → Matrix (Θ j) (Θ j) ℝ := fun j ↦ (B j)ᵀ * B j
  have huniv : partialSquareKron S Finset.univ = S := by
    ext j a b; simp [partialSquareKron]
  calc spectralNorm (modeKronOp S)
      = spectralNorm (modeKronOp (partialSquareKron S Finset.univ)) := by rw [huniv]
    _ ≤ ∏ j ∈ Finset.univ, spectralNorm (S j) :=
        spectralNorm_modeKronOp_partialSquareKron_le S Finset.univ
    _ = ∏ j : ι, spectralNorm (B j) ^ 2 :=
        Finset.prod_congr rfl fun j _ ↦ spectralNorm_transpose_mul_self (B j)

end KroneckerSpectralNorm

/-! ### 2. Column-Space QR Reduction of `smlnFactor` and `smlnModeProj` -/

section QRColumnSpaceReduction

variable {d : ℕ} {n r s : Fin d → ℕ}

/-- If `L : Matrix α β ℝ` has injective `L.mulVec` (full column rank), then `L.pinv * L = 1`. -/
theorem pinv_mul_self_of_mulVec_injective {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {L : Matrix α β ℝ} (hL : Function.Injective L.mulVec) :
    L.pinv * L = 1 := by
  have hunit : IsUnit (Lᴴ * L) :=
    (isUnit_conjTranspose_mul_self_iff_mulVec_injective L).mpr hL
  rw [pinv_eq_of_mulVec_injective hL, Matrix.mul_assoc,
    nonsing_inv_mul (Lᴴ * L) ((isUnit_iff_isUnit_det _).mp hunit)]

/-- If `A' = L * R₀` where `L : Matrix α β ℝ` has full column rank (`Function.Injective L.mulVec`)
and `R₀ : Matrix β β ℝ` is invertible (`IsUnit R₀`), then `(L * R₀).pinv = R₀⁻¹ * L.pinv`. -/
theorem pinv_mul_of_mulVec_injective_of_isUnit {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {L : Matrix α β ℝ} {R₀ : Matrix β β ℝ}
    (hL : Function.Injective L.mulVec) (hR₀ : IsUnit R₀) :
    (L * R₀).pinv = R₀⁻¹ * L.pinv := by
  have hdet : IsUnit R₀.det := (isUnit_iff_isUnit_det R₀).mp hR₀
  have hRR' : R₀ * R₀⁻¹ = 1 := R₀.mul_nonsing_inv hdet
  have hR'R : R₀⁻¹ * R₀ = 1 := R₀.nonsing_inv_mul hdet
  have hLL : L.pinv * L = 1 := pinv_mul_self_of_mulVec_injective hL
  have hAG : (L * R₀) * (R₀⁻¹ * L.pinv) = L * L.pinv := by
    calc (L * R₀) * (R₀⁻¹ * L.pinv) = L * (R₀ * R₀⁻¹) * L.pinv := by simp only [Matrix.mul_assoc]
      _ = L * L.pinv := by rw [hRR', Matrix.mul_one]
  have hGA : (R₀⁻¹ * L.pinv) * (L * R₀) = 1 := by
    calc (R₀⁻¹ * L.pinv) * (L * R₀) = R₀⁻¹ * (L.pinv * L) * R₀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hLL, Matrix.mul_one, hR'R]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, ← Matrix.mul_assoc, mul_pinv_mul_self]
  · rw [hGA, Matrix.one_mul]
  · rw [hAG]
    exact isHermitian_mul_pinv L
  · rw [hGA]
    exact isHermitian_one

/-- When `Ω_k = Q_k * R_k` and `Ψ_k = Y_kᵀ Ω_k` has full column rank
(`Function.Injective (smlnPsi A X Y k).mulVec`), both `R_k` is invertible (`IsUnit R_k`) and
`Y_kᵀ Q_k` has full column rank (`Function.Injective ((Y k)ᵀ * Q k).mulVec`). -/
theorem isUnit_and_mulVec_injective_of_smlnOmega_qr
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d)
    {Q_k : Matrix (Fin (n k)) (Fin (r k)) ℝ} {R_k : Matrix (Fin (r k)) (Fin (r k)) ℝ}
    (hQR : smlnOmega A X Y k = Q_k * R_k)
    (hΨ : Function.Injective (smlnPsi A X Y k).mulVec) :
    IsUnit R_k ∧ Function.Injective ((Y k)ᵀ * Q_k).mulVec := by
  have hΨ_eq : smlnPsi A X Y k = ((Y k)ᵀ * Q_k) * R_k := by
    rw [smlnPsi_def, hQR, Matrix.mul_assoc]
  have hR_inj : Function.Injective R_k.mulVec := fun u v huv ↦ hΨ <| by
    rw [hΨ_eq, ← mulVec_mulVec, huv, mulVec_mulVec]
  have hR_unit : IsUnit R_k := (mulVec_injective_iff_isUnit).mp hR_inj
  have hdet : IsUnit R_k.det := (isUnit_iff_isUnit_det R_k).mp hR_unit
  have hYQ_inj : Function.Injective ((Y k)ᵀ * Q_k).mulVec := fun u v huv ↦ by
    have hu : R_k *ᵥ (R_k⁻¹ *ᵥ u) = u := by
      rw [mulVec_mulVec, R_k.mul_nonsing_inv hdet, one_mulVec]
    have hv : R_k *ᵥ (R_k⁻¹ *ᵥ v) = v := by
      rw [mulVec_mulVec, R_k.mul_nonsing_inv hdet, one_mulVec]
    have hΨ_u : (smlnPsi A X Y k) *ᵥ (R_k⁻¹ *ᵥ u) = ((Y k)ᵀ * Q_k) *ᵥ u := by
      rw [hΨ_eq, ← mulVec_mulVec, hu]
    have hΨ_v : (smlnPsi A X Y k) *ᵥ (R_k⁻¹ *ᵥ v) = ((Y k)ᵀ * Q_k) *ᵥ v := by
      rw [hΨ_eq, ← mulVec_mulVec, hv]
    have hΨ_uv : (smlnPsi A X Y k) *ᵥ (R_k⁻¹ *ᵥ u) = (smlnPsi A X Y k) *ᵥ (R_k⁻¹ *ᵥ v) := by
      rw [hΨ_u, hΨ_v, huv]
    have hinv_eq := hΨ hΨ_uv
    rw [← hu, ← hv, hinv_eq]
  exact ⟨hR_unit, hYQ_inj⟩

/-- **QR column-space reduction of `smlnFactor`, `smlnModeProj`, and `‖smlnFactor‖_2`**
(`accepted_paper.tex` lines 346, 362–364): if `Ω_k = Q_k * R_k` with `Q_k.IsOrthonormalCols` and
`Ψ_k = Y_kᵀ Ω_k` has full column rank (`Function.Injective (smlnPsi A X Y k).mulVec`), then:
1. `smlnFactor A X Y k = Q_k * ((Y k)ᵀ * Q_k).pinv`,
2. `smlnModeProj A X Y k = Q_k * ((Y k)ᵀ * Q_k).pinv * (Y k)ᵀ`,
3. `spectralNorm (smlnFactor A X Y k) = spectralNorm (Q_k * ((Y k)ᵀ * Q_k).pinv)`, and
4. `spectralNorm (Q_k * ((Y k)ᵀ * Q_k).pinv) = spectralNorm (((Y k)ᵀ * Q_k).pinv)`. -/
theorem smlnFactor_and_proj_eq_of_qr
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d)
    {Q_k : Matrix (Fin (n k)) (Fin (r k)) ℝ} {R_k : Matrix (Fin (r k)) (Fin (r k)) ℝ}
    (hQR : smlnOmega A X Y k = Q_k * R_k) (hQ : Q_k.IsOrthonormalCols)
    (hΨ : Function.Injective (smlnPsi A X Y k).mulVec) :
    smlnFactor A X Y k = Q_k * ((Y k)ᵀ * Q_k).pinv ∧
      smlnModeProj A X Y k = Q_k * ((Y k)ᵀ * Q_k).pinv * (Y k)ᵀ ∧
      spectralNorm (smlnFactor A X Y k) = spectralNorm (Q_k * ((Y k)ᵀ * Q_k).pinv) ∧
      spectralNorm (Q_k * ((Y k)ᵀ * Q_k).pinv) = spectralNorm (((Y k)ᵀ * Q_k).pinv) := by
  obtain ⟨hR_unit, hYQ_inj⟩ := isUnit_and_mulVec_injective_of_smlnOmega_qr A X Y k hQR hΨ
  have hdet : IsUnit R_k.det := (isUnit_iff_isUnit_det R_k).mp hR_unit
  have hΨ_eq : smlnPsi A X Y k = ((Y k)ᵀ * Q_k) * R_k := by
    rw [smlnPsi_def, hQR, Matrix.mul_assoc]
  have hpinv : (smlnPsi A X Y k).pinv = R_k⁻¹ * ((Y k)ᵀ * Q_k).pinv := by
    rw [hΨ_eq]
    exact pinv_mul_of_mulVec_injective_of_isUnit hYQ_inj hR_unit
  have hfac : smlnFactor A X Y k = Q_k * ((Y k)ᵀ * Q_k).pinv := by
    rw [smlnFactor_def, hQR, hpinv]
    calc (Q_k * R_k) * (R_k⁻¹ * ((Y k)ᵀ * Q_k).pinv)
        = Q_k * (R_k * R_k⁻¹) * ((Y k)ᵀ * Q_k).pinv := by simp only [Matrix.mul_assoc]
      _ = Q_k * ((Y k)ᵀ * Q_k).pinv := by rw [R_k.mul_nonsing_inv hdet, Matrix.mul_one]
  have hproj : smlnModeProj A X Y k = Q_k * ((Y k)ᵀ * Q_k).pinv * (Y k)ᵀ := by
    rw [smlnModeProj_eq_mul_transpose, hfac]
  exact ⟨hfac, hproj, congr_arg spectralNorm hfac, hQ.spectralNorm_mul_left _⟩

end QRColumnSpaceReduction

/-! ### 3. Equation (4): Telescoping and Matricization Error Decomposition -/

section Equation4Telescoping

variable {d : ℕ} {n r s : Fin d → ℕ}

/-- Prefix oblique mode-projector family equal to `smlnModeProj A X Y j` on modes `j < m` and the
identity matrix `1` on modes `j ≥ m`. -/
noncomputable def prefixObliqueProj (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (m : ℕ) (j : Fin d) :
    Matrix (Fin (n j)) (Fin (n j)) ℝ :=
  if j.1 < m then smlnModeProj A X Y j else 1

/-- Definitional expansion of `prefixObliqueProj`. -/
theorem prefixObliqueProj_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (m : ℕ) (j : Fin d) :
    prefixObliqueProj A X Y m j = if j.1 < m then smlnModeProj A X Y j else 1 := by rfl

/-- On prefix modes `j < m`, `prefixObliqueProj A X Y m j = smlnModeProj A X Y j`. -/
@[simp, grind =] theorem prefixObliqueProj_of_lt (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) {m : ℕ} {j : Fin d} (hj : j.1 < m) :
    prefixObliqueProj A X Y m j = smlnModeProj A X Y j := by
  simp [prefixObliqueProj_def, hj]

/-- On modes `j ≥ m`, `prefixObliqueProj A X Y m j = 1`. -/
@[simp, grind =] theorem prefixObliqueProj_of_le (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) {m : ℕ} {j : Fin d} (hj : m ≤ j.1) :
    prefixObliqueProj A X Y m j = 1 := by
  rw [prefixObliqueProj_def, ite_eq_right_iff.mpr fun hlt ↦ False.elim (Nat.not_lt_of_ge hj hlt)]

/-- The `m`-step prefix-projected tensor `A ×_{i=1}^m P_i` (`accepted_paper.tex` lines 353–356). -/
noncomputable def smlnPrefixApprox (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (m : ℕ) :
    ((k : Fin d) → Fin (n k)) → ℝ :=
  multilinearContract (prefixObliqueProj A X Y m) A

/-- Definitional expansion of `smlnPrefixApprox`. -/
theorem smlnPrefixApprox_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (m : ℕ) :
    smlnPrefixApprox A X Y m = multilinearContract (prefixObliqueProj A X Y m) A := by rfl

/-- At `m = 0`, `smlnPrefixApprox A X Y 0 = A`. -/
@[simp, grind =] theorem smlnPrefixApprox_zero (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnPrefixApprox A X Y 0 = A := by
  rw [smlnPrefixApprox_def,
    show prefixObliqueProj A X Y 0 = fun _ ↦ 1 from
      funext fun j ↦ prefixObliqueProj_of_le A X Y (Nat.zero_le j.1),
    multilinearContract_one]

/-- At `m = d`, `smlnPrefixApprox A X Y d = smlnApprox A X Y`. -/
@[simp, grind =] theorem smlnPrefixApprox_self (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnPrefixApprox A X Y d = smlnApprox A X Y := by
  rw [smlnPrefixApprox_def, smlnApprox_def,
    show prefixObliqueProj A X Y d = smlnModeProj A X Y from
      funext fun j ↦ prefixObliqueProj_of_lt A X Y j.2]

/-- Advancing `smlnPrefixApprox` from `m` to `m + 1` applies `modeEndo ⟨m, hm⟩ (P_{⟨m, hm⟩})`. -/
theorem smlnPrefixApprox_succ (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) {m : ℕ} (hm : m < d) :
    smlnPrefixApprox A X Y (m + 1) =
      modeEndo ⟨m, hm⟩ (smlnModeProj A X Y ⟨m, hm⟩) (smlnPrefixApprox A X Y m) := by
  rw [smlnPrefixApprox_def, smlnPrefixApprox_def, modeEndo_def,
    multilinearContract_multilinearContract]
  congr 1; funext j
  by_cases hj : j = ⟨m, hm⟩
  · subst hj; simp
  · have hval : j.1 ≠ m := fun heq ↦ hj (Fin.ext heq)
    rw [singleModeEndo_ne _ _ hj, Matrix.one_mul]
    by_cases hlt : j.1 < m
    · rw [prefixObliqueProj_of_lt A X Y hlt,
        prefixObliqueProj_of_lt A X Y (Nat.lt_succ_of_lt hlt)]
    · have hge : m + 1 ≤ j.1 :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hval.symm)
      rw [prefixObliqueProj_of_le A X Y (Nat.le_of_not_lt hlt),
        prefixObliqueProj_of_le A X Y hge]

/-- The prefix Kronecker oblique projection matrix `I ⊗ P_{⊗_{< k}}ᵀ`
(`accepted_paper.tex` line 356), defined as `(⨂_{j ≠ k} prefixObliqueProj A X Y k.1 j.1)ᵀ`. -/
noncomputable def prefixObliqueKron (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    Matrix (ModeComplIdx n k) (ModeComplIdx n k) ℝ :=
  (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ prefixObliqueProj A X Y k.1 j.1))ᵀ

/-- Definitional expansion of `prefixObliqueKron`. -/
theorem prefixObliqueKron_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    prefixObliqueKron A X Y k =
      (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ prefixObliqueProj A X Y k.1 j.1))ᵀ := by rfl

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_modeUnfold_eq (k : Fin d) (Z : ((j : Fin d) → Fin (n j)) → ℝ) :
    ‖modeUnfold k Z‖ = frobeniusNorm Z := by
  refine (sq_eq_sq₀ (norm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    sq_frobeniusNorm, frobeniusInner_def,
    ← Fintype.sum_prod_type (f := fun p ↦ modeUnfold k Z p.1 p.2 * modeUnfold k Z p.1 p.2)]
  let e := Equiv.piSplitAt k (fun j ↦ Fin (n j))
  refine (Fintype.sum_equiv e _ _ fun θ ↦ ?_).symm
  have hθ : (fun j ↦ if h : j = k then h ▸ (e θ).1 else (e θ).2 ⟨j, h⟩) = θ := funext fun j ↦ by
    by_cases hj : j = k
    · subst hj; simp [e]
    · simp [e, hj]
  rw [modeUnfold_apply, hθ]

/-- Mode-`k` matricization of `smlnPrefixApprox A X Y k.1` equals `A_k (I ⊗ P_{⊗_{< k}}ᵀ)`. -/
theorem modeUnfold_smlnPrefixApprox_eq (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    modeUnfold k (smlnPrefixApprox A X Y k.1) =
      modeUnfold k A * prefixObliqueKron A X Y k := by
  rw [smlnPrefixApprox_def, modeUnfold_multilinearContract,
    prefixObliqueProj_of_le A X Y le_rfl, Matrix.one_mul, prefixObliqueKron_def]

/-- Mode-`k` matricization of `smlnPrefixApprox A X Y (k.1 + 1)` equals
`P_k A_k (I ⊗ P_{⊗_{< k}}ᵀ)`. -/
theorem modeUnfold_smlnPrefixApprox_succ_eq (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    modeUnfold k (smlnPrefixApprox A X Y (k.1 + 1)) =
      smlnModeProj A X Y k * (modeUnfold k A * prefixObliqueKron A X Y k) := by
  rw [smlnPrefixApprox_succ A X Y k.2, modeEndo_def, modeUnfold_multilinearContract,
    singleModeEndo_same]
  have hrest : (fun j : {j : Fin d // j ≠ k} ↦
        singleModeEndo (Θ := fun a ↦ Fin (n a)) k (smlnModeProj A X Y k) j.1) =
      fun j : {j : Fin d // j ≠ k} ↦ (1 : Matrix (Fin (n j.1)) (Fin (n j.1)) ℝ) :=
    funext fun j ↦ singleModeEndo_ne (Θ := fun a ↦ Fin (n a)) k (smlnModeProj A X Y k) j.2
  rw [hrest, modeKronOp_one, Matrix.transpose_one, Matrix.mul_one,
    modeUnfold_smlnPrefixApprox_eq]

open scoped Matrix.Norms.Frobenius in
/-- **Equation (4): Telescoping and matricization error decomposition**
(`\label{eq: sum_and_substract}`, `accepted_paper.tex` line 356):
`‖A - Â‖_F ≤ ∑_{k=1}^d ‖A ×_{i=1}^{k-1} P_i - A ×_{i=1}^k P_i‖_F =
∑_{k=1}^d ‖A_k (I ⊗ P_{⊗_{< k}}ᵀ) - P_k A_k (I ⊗ P_{⊗_{< k}}ᵀ)‖_F`. -/
theorem smln_error_le_sum_and_substract (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    frobeniusNorm (A - smlnApprox A X Y) ≤
      ∑ k : Fin d,
        frobeniusNorm (smlnPrefixApprox A X Y k.1 - smlnPrefixApprox A X Y (k.1 + 1)) ∧
    (∑ k : Fin d,
        frobeniusNorm (smlnPrefixApprox A X Y k.1 - smlnPrefixApprox A X Y (k.1 + 1))) =
      ∑ k : Fin d,
        ‖modeUnfold k A * prefixObliqueKron A X Y k -
          smlnModeProj A X Y k * (modeUnfold k A * prefixObliqueKron A X Y k)‖ := by
  refine ⟨?_, ?_⟩
  · have hrec : ∀ (m : ℕ) (hm : m ≤ d),
        frobeniusNorm (A - smlnPrefixApprox A X Y m) ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < m),
            frobeniusNorm (smlnPrefixApprox A X Y k.1 - smlnPrefixApprox A X Y (k.1 + 1)) := by
      intro m hm
      induction m with
      | zero =>
        rw [smlnPrefixApprox_zero, sub_self, frobeniusNorm_zero]
        simp
      | succ m ih =>
        let km : Fin d := ⟨m, hm⟩
        have hsplit : A - smlnPrefixApprox A X Y (m + 1) =
            (A - smlnPrefixApprox A X Y m) +
              (smlnPrefixApprox A X Y m - smlnPrefixApprox A X Y (m + 1)) := by abel
        have hfilter : Finset.univ.filter (fun k : Fin d ↦ k.1 < m + 1) =
            insert km (Finset.univ.filter (fun k : Fin d ↦ k.1 < m)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, km]
          omega
        have hnotmem : km ∉ Finset.univ.filter (fun k : Fin d ↦ k.1 < m) := by simp [km]
        rw [hfilter, Finset.sum_insert hnotmem, hsplit]
        have htri := frobeniusNorm_add_le (A - smlnPrefixApprox A X Y m)
          (smlnPrefixApprox A X Y m - smlnPrefixApprox A X Y (m + 1))
        have hih := ih (Nat.le_of_succ_le hm)
        linarith
    have hall : Finset.univ.filter (fun k : Fin d ↦ k.1 < d) = Finset.univ := by ext k; simp
    simpa only [smlnPrefixApprox_self, hall] using hrec d le_rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← frobenius_norm_modeUnfold_eq k,
      show modeUnfold k (smlnPrefixApprox A X Y k.1 - smlnPrefixApprox A X Y (k.1 + 1)) =
        modeUnfold k (smlnPrefixApprox A X Y k.1) -
          modeUnfold k (smlnPrefixApprox A X Y (k.1 + 1)) by
        ext i rest; simp [modeUnfold_apply],
      modeUnfold_smlnPrefixApprox_eq, modeUnfold_smlnPrefixApprox_succ_eq]

end Equation4Telescoping

/-! ### 4. Matricized Addend Bound -/

section MatricizedAddend

variable {d : ℕ} {n r s : Fin d → ℕ}

/-- Prefix factor matrix family equal to `smlnFactor A X Y j` on modes `j < m` and the identity
matrix `1` on modes `j ≥ m`. -/
noncomputable def prefixFactorMatrix (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (m : ℕ) (j : Fin d) :
    Matrix (Fin (n j)) (Fin (seqModeProdDim n s m j)) ℝ :=
  Matrix.of fun a b ↦
    if hj : j.1 < m then
      smlnFactor A X Y j a (Fin.cast (seqModeProdDim_apply_lt n s hj) b)
    else
      if a.1 = b.1 then 1 else 0

/-- Definitional expansion of `prefixFactorMatrix`. -/
theorem prefixFactorMatrix_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (m : ℕ) (j : Fin d) :
    prefixFactorMatrix A X Y m j = Matrix.of fun a b ↦
      if hj : j.1 < m then
        smlnFactor A X Y j a (Fin.cast (seqModeProdDim_apply_lt n s hj) b)
      else
        if a.1 = b.1 then 1 else 0 := by rfl

/-- For every mode `j : Fin d`, `prefixObliqueProj A X Y m j` factors as
`prefixFactorMatrix A X Y m j * prefixSketchMatrix Y m j` (`P_j = F_j Y_jᵀ` for `j < m` and
`1 = 1 * 1` for `j ≥ m`). -/
theorem prefixObliqueProj_eq_mul (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (m : ℕ) (j : Fin d) :
    prefixObliqueProj A X Y m j =
      prefixFactorMatrix A X Y m j * prefixSketchMatrix Y m j := by
  ext a b
  by_cases hj : j.1 < m
  · simp only [prefixObliqueProj_of_lt A X Y hj, smlnModeProj_eq_mul_transpose,
      Matrix.mul_apply, prefixFactorMatrix_def, prefixSketchMatrix_def, of_apply, hj,
      ↓reduceDIte]
    exact Fintype.sum_equiv (finCongr (seqModeProdDim_apply_lt n s hj)).symm
      (fun x ↦ smlnFactor A X Y j a x * (Y j)ᵀ x b)
      (fun y ↦ smlnFactor A X Y j a (Fin.cast (seqModeProdDim_apply_lt n s hj) y) *
        (Y j)ᵀ (Fin.cast (seqModeProdDim_apply_lt n s hj) y) b)
      fun x ↦ by simp [finCongr]
  · simp only [prefixObliqueProj_of_le A X Y (Nat.le_of_not_lt hj), Matrix.mul_apply,
      prefixFactorMatrix_def, prefixSketchMatrix_def, of_apply, hj, ↓reduceDIte]
    rw [Finset.sum_eq_single (Fin.cast (seqModeProdDim_apply_ge n s hj).symm a)]
    · simp [Matrix.one_apply, Fin.ext_iff]
    · intro x _ hx
      have hne : a.1 ≠ x.1 := fun heq ↦ hx (Fin.ext heq.symm)
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))

/-- The transposed prefix Kronecker factor matrix `I ⊗ F_{⊗_{< k}}ᵀ`
(`accepted_paper.tex` lines 358–364). -/
noncomputable def prefixFactorKron (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    Matrix (SMLNSketchColIdx n s k) (ModeComplIdx n k) ℝ :=
  (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ prefixFactorMatrix A X Y k.1 j.1))ᵀ

/-- Definitional expansion of `prefixFactorKron`. -/
theorem prefixFactorKron_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    prefixFactorKron A X Y k =
      (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ prefixFactorMatrix A X Y k.1 j.1))ᵀ := by rfl

/-- **Kronecker factorization `I ⊗ P_{⊗_{< k}}ᵀ = (I ⊗ Y_{⊗_{< k}}) (I ⊗ F_{⊗_{< k}}ᵀ)`**
(`accepted_paper.tex` lines 262, 358–364). -/
theorem prefixObliqueKron_eq_prefixKronEmbed_mul (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    prefixObliqueKron A X Y k = prefixKronEmbed Y k * prefixFactorKron A X Y k := by
  rw [prefixObliqueKron_def, prefixKronEmbed_def, prefixFactorKron_def,
    ← transpose_mul, modeKronOp_mul]
  exact congr_arg transpose (congr_arg modeKronOp
    (funext fun j ↦ prefixObliqueProj_eq_mul A X Y k.1 j.1))

private lemma spectralNorm_prefixFactorMatrix_of_lt (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) {m : ℕ} {j : Fin d} (hj : j.1 < m) :
    spectralNorm (prefixFactorMatrix A X Y m j) = spectralNorm (smlnFactor A X Y j) := by
  let E : Matrix (Fin (s j)) (Fin (seqModeProdDim n s m j)) ℝ :=
    (1 : Matrix (Fin (s j)) (Fin (s j)) ℝ).submatrix id
      (Fin.cast (seqModeProdDim_apply_lt n s hj))
  have hfac : prefixFactorMatrix A X Y m j = smlnFactor A X Y j * Eᵀᵀ := by
    ext a b
    simp only [prefixFactorMatrix_def, of_apply, hj, ↓reduceDIte, E, transpose_transpose,
      Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (Fin.cast (seqModeProdDim_apply_lt n s hj) b)]
    · simp
    · intro x _ hx
      simp [hx]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hE : Eᵀ.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    ext a b
    simp only [E, transpose_transpose, Matrix.mul_apply, transpose_apply, submatrix_apply,
      id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (Fin.cast (seqModeProdDim_apply_lt n s hj).symm a)]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · intro x _ hx
      have hne : a ≠ Fin.cast (seqModeProdDim_apply_lt n s hj) x :=
        fun heq ↦ hx (Fin.ext (by simp [heq]))
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hfac, hE.spectralNorm_mul_transpose_right]

private lemma spectralNorm_prefixFactorMatrix_of_ge (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) {m : ℕ} {j : Fin d} (hj : ¬ j.1 < m) :
    spectralNorm (prefixFactorMatrix A X Y m j) ≤ 1 := by
  have horth : (prefixFactorMatrix A X Y m j).IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    ext a b
    simp only [prefixFactorMatrix_def, Matrix.mul_apply, transpose_apply, of_apply, hj,
      ↓reduceDIte, Matrix.one_apply]
    rw [Finset.sum_eq_single (Fin.cast (seqModeProdDim_apply_ge n s hj) a)]
    · simp [Fin.ext_iff]
    · intro x _ hx
      have hne : x.1 ≠ a.1 := fun heq ↦ hx (Fin.ext heq)
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  exact horth.spectralNorm_le_one

/-- Spectral norm bound on `prefixFactorKron`:
`‖I ⊗ F_{⊗_{< k}}ᵀ‖_2 ≤ ∏_{i < k} ‖A_i (I ⊗ Y_{⊗_{< i}}) X_i (Y_iᵀ A_i (I ⊗ Y_{⊗_{< i}}) X_i)⁺‖_2`.
-/
theorem spectralNorm_prefixFactorKron_le (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    spectralNorm (prefixFactorKron A X Y k) ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
        spectralNorm (smlnFactor A X Y i) := by
  rw [prefixFactorKron_def, spectralNorm_transpose]
  refine (spectralNorm_modeKronOp_le _).trans ?_
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun j : {j : Fin d // j ≠ k} ↦ j.1.1 < k.1)]
  have hright : (∏ j ∈ Finset.univ.filter (fun j : {j : Fin d // j ≠ k} ↦ ¬ j.1.1 < k.1),
      spectralNorm (prefixFactorMatrix A X Y k.1 j.1)) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ spectralNorm_nonneg _) fun j hj ↦
      spectralNorm_prefixFactorMatrix_of_ge A X Y (Finset.mem_filter.mp hj).2
  have hleft : (∏ j ∈ Finset.univ.filter (fun j : {j : Fin d // j ≠ k} ↦ j.1.1 < k.1),
      spectralNorm (prefixFactorMatrix A X Y k.1 j.1)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
          spectralNorm (smlnFactor A X Y i) := by
    refine Finset.prod_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun j₁ _ j₂ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, fun hik ↦ by subst hik; exact Nat.lt_irrefl i.1 (Finset.mem_filter.mp hi).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
      fun j hj ↦ spectralNorm_prefixFactorMatrix_of_lt A X Y (Finset.mem_filter.mp hj).2
  calc (∏ j ∈ Finset.univ.filter (fun j : {j : Fin d // j ≠ k} ↦ j.1.1 < k.1),
          spectralNorm (prefixFactorMatrix A X Y k.1 j.1)) *
        (∏ j ∈ Finset.univ.filter (fun j : {j : Fin d // j ≠ k} ↦ ¬ j.1.1 < k.1),
          spectralNorm (prefixFactorMatrix A X Y k.1 j.1))
      ≤ (∏ j ∈ Finset.univ.filter (fun j : {j : Fin d // j ≠ k} ↦ j.1.1 < k.1),
          spectralNorm (prefixFactorMatrix A X Y k.1 j.1)) * 1 :=
        mul_le_mul_of_nonneg_left hright
          (Finset.prod_nonneg fun j _ ↦ spectralNorm_nonneg _)
    _ = ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
          spectralNorm (smlnFactor A X Y i) := by rw [mul_one, hleft]

open scoped Matrix.Norms.Frobenius in
/-- **Matricized addend bound**
(`\label{eq: matricized_addend}`, `accepted_paper.tex` lines 358–361): for every mode `k : Fin d`,
`‖A_k (I ⊗ P_{⊗_{< k}}ᵀ) - P_k A_k (I ⊗ P_{⊗_{< k}}ᵀ)‖_F ≤
‖A_k (I ⊗ Y_{⊗_{< k}}) - P_k A_k (I ⊗ Y_{⊗_{< k}})‖_F ∏_{i < k} ‖Ω_i Ψ_i⁺‖_2`. -/
theorem matricized_addend_bound (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    ‖modeUnfold k A * prefixObliqueKron A X Y k -
        smlnModeProj A X Y k * (modeUnfold k A * prefixObliqueKron A X Y k)‖ ≤
      ‖modeUnfold k A * prefixKronEmbed Y k -
          smlnModeProj A X Y k * (modeUnfold k A * prefixKronEmbed Y k)‖ *
        ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
          spectralNorm (smlnFactor A X Y i) := by
  have hfac : modeUnfold k A * prefixObliqueKron A X Y k -
        smlnModeProj A X Y k * (modeUnfold k A * prefixObliqueKron A X Y k) =
      (modeUnfold k A * prefixKronEmbed Y k -
        smlnModeProj A X Y k * (modeUnfold k A * prefixKronEmbed Y k)) *
        prefixFactorKron A X Y k := by
    rw [prefixObliqueKron_eq_prefixKronEmbed_mul, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [hfac]
  exact (frobenius_norm_mul_le_mul_spectralNorm _ _).trans
    (mul_le_mul_of_nonneg_left (spectralNorm_prefixFactorKron_le A X Y k) (norm_nonneg _))

open scoped Matrix.Norms.Frobenius in
/-- QR-reduced equality for the matricized addend bound (`\label{eq: matricized_addend}`,
`accepted_paper.tex` lines 362–364). -/
theorem matricized_addend_qr_eq (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (Q : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ)
    (hQR : ∀ i : Fin d, smlnOmega A X Y i = Q i * R_mat i)
    (hQ : ∀ i : Fin d, (Q i).IsOrthonormalCols)
    (hΨ : ∀ i : Fin d, Function.Injective (smlnPsi A X Y i).mulVec) (k : Fin d) :
    ‖modeUnfold k A * prefixKronEmbed Y k -
        smlnModeProj A X Y k * (modeUnfold k A * prefixKronEmbed Y k)‖ *
      (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
        spectralNorm (smlnFactor A X Y i)) =
    ‖modeUnfold k A * prefixKronEmbed Y k -
        (Q k * ((Y k)ᵀ * Q k).pinv * (Y k)ᵀ) * (modeUnfold k A * prefixKronEmbed Y k)‖ *
      (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
        spectralNorm (Q i * ((Y i)ᵀ * Q i).pinv)) := by
  congr 1
  · rw [(smlnFactor_and_proj_eq_of_qr A X Y k (hQR k) (hQ k) (hΨ k)).2.1]
  · exact Finset.prod_congr rfl fun i _ ↦
      (smlnFactor_and_proj_eq_of_qr A X Y i (hQR i) (hQ i) (hΨ i)).2.2.1

end MatricizedAddend

end Papers.arxiv_2407_03849
