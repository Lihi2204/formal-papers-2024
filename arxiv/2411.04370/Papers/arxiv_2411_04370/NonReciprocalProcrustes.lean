module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Bruno Clerckx, "Non-Reciprocal
   Beyond Diagonal RIS: Multiport Network Models and Performance Benefits in Full-Duplex
   Systems", arXiv:2411.04370 (v2), https://arxiv.org/abs/2411.04370v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04370.ReciprocalDesign
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.Basic
public import PaperLib.Analysis.Matrix.SingularValueRearrangement

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef

/-!
# Non-Reciprocal BD-RIS Unitary Procrustes Design (`arXiv:2411.04370v2`)

This module formalizes Section IV.D and the Appendix of Hongyu Li and Bruno Clerckx,
*Non-Reciprocal Beyond Diagonal RIS: Multiport Network Models and Performance Benefits in
Full-Duplex Systems* (`arXiv:2411.04370v2`), under standard Lean axioms:

1. **Target and incident channel matrices** (Eqs. (41a)–(41b)):
   `targetMatrixSS`, `targetMatrixNoSS`, and `incidentMatrix`, together with column formulas and
   Frobenius norm identities `‖X‖ = √2`, `‖Y‖ = √2`.
2. **Rectangular singular-value blocks and aligned SVD** (`rectDiagLeft`, `rectDiagRight`,
   `rectDiagLeft_mul_rectDiagRight`, `IsAlignedSVD`), valid for every finite index type `ι`.
3. **Proposition 1 and Appendix** (Eqs. (40), (42)–(45), (56)–(61)):
   - Property 1 (`prop1_property1_isLeast`, `prop1_property1_attained`): unitary Procrustes
     global optimality of $\mathbf{\Theta}^{\mathsf{NR}} = \mathbf{U}\mathbf{V}^\mathsf{H}$.
   - Property 2 (`prop1_property2_global_min`): global minimum $4 - 2\,\|\mathbf{X}\mathbf{Y}
     ^\mathsf{H}\|_1$.
   - Property 3 (`prop1_property3_le`, `prop1_property3_eq_of_isAlignedSVD`): singular-value
     product upper bound and attainment under `IsAlignedSVD X Yᴴ`.
   - Property 4 (`prop1_property4_sum_sq_eq_two`, `prop1_property4_bounds`,
     `prop1_property4_upper_eq_iff`, `prop1_property4_lower_eq_iff`): norm-constrained singular
     value bounds $\sqrt{2} \le \sigma_{\mathbf{X},1}\sigma_{\mathbf{Y},1} +
     \sigma_{\mathbf{X},2}\sigma_{\mathbf{Y},2} \le 2$ and exact equality characterizations.
4. **Corollary 1** (`corollary1_ss`, `corollary1_noSS`): simultaneous achievement of downlink and
   uplink channel-strength upper bounds by $\mathbf{\Theta}^{\mathsf{NR}}$ when `X` and `Yᴴ` have
   aligned singular vectors and identical singular values.
5. **Remark 3 and strict non-reciprocal advantage witness**:
   `remark3_eq_map_star_mul_swap_ss`, `remark3_eq_map_star_mul_swap_noSS`,
   `remark3_alignedSVD_of_eq_map_star_mul_swap`, and `remark3_strict_advantage_witness` on
   `Fin 3`.

## Source correspondence

- `FINAL_VERSION.tex` Sec. IV.D, Eqs. (40)–(41b): `targetMatrixSS`, `targetMatrixNoSS`,
  `incidentMatrix`, `norm_targetMatrixSS`, `norm_targetMatrixNoSS`, `norm_incidentMatrix`.
- `FINAL_VERSION.tex` Sec. IV.D & Appendix, Proposition 1, Eqs. (42)–(45), (56)–(61):
  `rectDiagLeft`, `rectDiagRight`, `rectDiagLeft_mul_rectDiagRight`, `IsAlignedSVD`,
  `prop1_property1_isLeast`, `prop1_property1_attained`, `prop1_property2_global_min`,
  `prop1_property3_le`, `prop1_property3_eq_of_isAlignedSVD`, `prop1_property4_sum_sq_eq_two`,
  `prop1_property4_bounds`, `prop1_property4_upper_eq_iff`, `prop1_property4_lower_eq_iff`.
- `FINAL_VERSION.tex` Sec. IV.D, Corollary 1: `corollary1_ss`, `corollary1_noSS`.
- `FINAL_VERSION.tex` Sec. IV.D, Remark 3: `remark3_eq_map_star_mul_swap_ss`,
  `remark3_eq_map_star_mul_swap_noSS`, `remark3_alignedSVD_of_eq_map_star_mul_swap`,
  `remark3_strict_advantage_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_04370

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace ComplexOrder

/-! ### 1. Target and Incident Channel Matrices (Eqs. (41a)–(41b)) -/

section TargetAndIncident

/-- Target matrix $\mathbf{X} = [\alpha_D \bar{\mathbf{h}}_{R_DI}^*,
\alpha_U \bar{\mathbf{h}}_{BI}^*]$ for the structural-scattering Procrustes problem, Eq. (41a). -/
noncomputable def targetMatrixSS {ι : Type*} [Fintype ι]
    (h_RDI h_BI h_ITU : ι → ℂ) : Matrix ι (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if j = 0 then alphaD h_RDI h_BI * star (normalizeVec h_RDI i)
    else alphaU h_BI h_ITU * star (normalizeVec h_BI i)

/-- Definitional unfolding of `targetMatrixSS`. -/
theorem targetMatrixSS_def {ι : Type*} [Fintype ι] (h_RDI h_BI h_ITU : ι → ℂ) :
    targetMatrixSS h_RDI h_BI h_ITU = Matrix.of fun i j ↦
      if j = 0 then alphaD h_RDI h_BI * star (normalizeVec h_RDI i)
      else alphaU h_BI h_ITU * star (normalizeVec h_BI i) := by
  rfl

/-- Entrywise evaluation of `targetMatrixSS`. -/
@[simp, grind =]
theorem targetMatrixSS_apply {ι : Type*} [Fintype ι]
    (h_RDI h_BI h_ITU : ι → ℂ) (i : ι) (j : Fin 2) :
    targetMatrixSS h_RDI h_BI h_ITU i j =
      if j = 0 then alphaD h_RDI h_BI * star (normalizeVec h_RDI i)
      else alphaU h_BI h_ITU * star (normalizeVec h_BI i) := by
  rfl

/-- Column `0` of `targetMatrixSS` equals `alphaD h_RDI h_BI • star (normalizeVec h_RDI)`. -/
@[simp]
theorem targetMatrixSS_col_zero {ι : Type*} [Fintype ι] (h_RDI h_BI h_ITU : ι → ℂ) :
    (targetMatrixSS h_RDI h_BI h_ITU).col 0 =
      alphaD h_RDI h_BI • star (normalizeVec h_RDI) := by
  ext i; rfl

/-- Column `1` of `targetMatrixSS` equals `alphaU h_BI h_ITU • star (normalizeVec h_BI)`. -/
@[simp]
theorem targetMatrixSS_col_one {ι : Type*} [Fintype ι] (h_RDI h_BI h_ITU : ι → ℂ) :
    (targetMatrixSS h_RDI h_BI h_ITU).col 1 =
      alphaU h_BI h_ITU • star (normalizeVec h_BI) := by
  ext i; rfl

/-- Target matrix $\mathbf{X} = [\bar{\mathbf{h}}_{R_DI}^*, \bar{\mathbf{h}}_{BI}^*]$ for
the Procrustes problem without structural scattering, Eq. (41a). -/
noncomputable def targetMatrixNoSS {ι : Type*} [Fintype ι]
    (h_RDI h_BI : ι → ℂ) : Matrix ι (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if j = 0 then star (normalizeVec h_RDI i) else star (normalizeVec h_BI i)

/-- Definitional unfolding of `targetMatrixNoSS`. -/
theorem targetMatrixNoSS_def {ι : Type*} [Fintype ι] (h_RDI h_BI : ι → ℂ) :
    targetMatrixNoSS h_RDI h_BI = Matrix.of fun i j ↦
      if j = 0 then star (normalizeVec h_RDI i) else star (normalizeVec h_BI i) := by
  rfl

/-- Entrywise evaluation of `targetMatrixNoSS`. -/
@[simp, grind =]
theorem targetMatrixNoSS_apply {ι : Type*} [Fintype ι]
    (h_RDI h_BI : ι → ℂ) (i : ι) (j : Fin 2) :
    targetMatrixNoSS h_RDI h_BI i j =
      if j = 0 then star (normalizeVec h_RDI i) else star (normalizeVec h_BI i) := by
  rfl

/-- Column `0` of `targetMatrixNoSS` equals `star (normalizeVec h_RDI)`. -/
@[simp]
theorem targetMatrixNoSS_col_zero {ι : Type*} [Fintype ι] (h_RDI h_BI : ι → ℂ) :
    (targetMatrixNoSS h_RDI h_BI).col 0 = star (normalizeVec h_RDI) := by
  ext i; rfl

/-- Column `1` of `targetMatrixNoSS` equals `star (normalizeVec h_BI)`. -/
@[simp]
theorem targetMatrixNoSS_col_one {ι : Type*} [Fintype ι] (h_RDI h_BI : ι → ℂ) :
    (targetMatrixNoSS h_RDI h_BI).col 1 = star (normalizeVec h_BI) := by
  ext i; rfl

/-- Incident channel matrix $\mathbf{Y} = [\bar{\mathbf{h}}_{BI}, \bar{\mathbf{h}}_{IT_U}]$,
Eq. (41b). -/
noncomputable def incidentMatrix {ι : Type*} [Fintype ι]
    (h_BI h_ITU : ι → ℂ) : Matrix ι (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if j = 0 then normalizeVec h_BI i else normalizeVec h_ITU i

/-- Definitional unfolding of `incidentMatrix`. -/
theorem incidentMatrix_def {ι : Type*} [Fintype ι] (h_BI h_ITU : ι → ℂ) :
    incidentMatrix h_BI h_ITU = Matrix.of fun i j ↦
      if j = 0 then normalizeVec h_BI i else normalizeVec h_ITU i := by
  rfl

/-- Entrywise evaluation of `incidentMatrix`. -/
@[simp, grind =]
theorem incidentMatrix_apply {ι : Type*} [Fintype ι]
    (h_BI h_ITU : ι → ℂ) (i : ι) (j : Fin 2) :
    incidentMatrix h_BI h_ITU i j =
      if j = 0 then normalizeVec h_BI i else normalizeVec h_ITU i := by
  rfl

/-- Column `0` of `incidentMatrix` equals `normalizeVec h_BI`. -/
@[simp]
theorem incidentMatrix_col_zero {ι : Type*} [Fintype ι] (h_BI h_ITU : ι → ℂ) :
    (incidentMatrix h_BI h_ITU).col 0 = normalizeVec h_BI := by
  ext i; rfl

/-- Column `1` of `incidentMatrix` equals `normalizeVec h_ITU`. -/
@[simp]
theorem incidentMatrix_col_one {ι : Type*} [Fintype ι] (h_BI h_ITU : ι → ℂ) :
    (incidentMatrix h_BI h_ITU).col 1 = normalizeVec h_ITU := by
  ext i; rfl

private lemma norm_toLp_star_vec {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    ‖WithLp.toLp 2 (star u)‖ = ‖WithLp.toLp 2 u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp [EuclideanSpace.norm_sq_eq]

private lemma re_conjTranspose_mul_self_diag {ι κ : Type*} [Fintype ι]
    (M : Matrix ι κ ℂ) (j : κ) :
    RCLike.re ((Mᴴ * M) j j) = ‖WithLp.toLp 2 (M.col j)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, map_sum, RCLike.ofReal_re]
  rfl

private lemma norm_matrix_fin_two_eq_sqrt_two {ι : Type*} [Fintype ι] (M : Matrix ι (Fin 2) ℂ)
    (h0 : ‖WithLp.toLp 2 (M.col 0)‖ = 1) (h1 : ‖WithLp.toLp 2 (M.col 1)‖ = 1) :
    ‖M‖ = Real.sqrt 2 := by
  have hsq : ‖M‖ ^ 2 = 2 := by
    simp only [Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, Matrix.trace,
      Matrix.diag_apply, Fin.sum_univ_two, map_add, re_conjTranspose_mul_self_diag, h0, h1]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg M), hsq]

/-- The Frobenius norm of `targetMatrixSS h_RDI h_BI h_ITU` equals `√2` for nonzero channels. -/
theorem norm_targetMatrixSS {ι : Type*} [Fintype ι] {h_RDI h_BI : ι → ℂ}
    (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0) (h_ITU : ι → ℂ) :
    ‖targetMatrixSS h_RDI h_BI h_ITU‖ = Real.sqrt 2 := by
  refine norm_matrix_fin_two_eq_sqrt_two _ ?_ ?_
  · rw [targetMatrixSS_col_zero]
    have hsmul : WithLp.toLp 2 (alphaD h_RDI h_BI • star (normalizeVec h_RDI)) =
        alphaD h_RDI h_BI • WithLp.toLp 2 (star (normalizeVec h_RDI)) := rfl
    rw [hsmul, norm_smul, alphaD_def, norm_phaseFactor, one_mul, norm_toLp_star_vec,
      norm_normalizeVec hRDI]
  · rw [targetMatrixSS_col_one]
    have hsmul : WithLp.toLp 2 (alphaU h_BI h_ITU • star (normalizeVec h_BI)) =
        alphaU h_BI h_ITU • WithLp.toLp 2 (star (normalizeVec h_BI)) := rfl
    rw [hsmul, norm_smul, alphaU_def, norm_phaseFactor, one_mul, norm_toLp_star_vec,
      norm_normalizeVec hBI]

/-- The Frobenius norm of `targetMatrixNoSS h_RDI h_BI` equals `√2` for nonzero channels. -/
theorem norm_targetMatrixNoSS {ι : Type*} [Fintype ι] {h_RDI h_BI : ι → ℂ}
    (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0) :
    ‖targetMatrixNoSS h_RDI h_BI‖ = Real.sqrt 2 := by
  refine norm_matrix_fin_two_eq_sqrt_two _ ?_ ?_
  · rw [targetMatrixNoSS_col_zero, norm_toLp_star_vec, norm_normalizeVec hRDI]
  · rw [targetMatrixNoSS_col_one, norm_toLp_star_vec, norm_normalizeVec hBI]

/-- The Frobenius norm of `incidentMatrix h_BI h_ITU` equals `√2` for nonzero channels. -/
theorem norm_incidentMatrix {ι : Type*} [Fintype ι] {h_BI h_ITU : ι → ℂ}
    (hBI : h_BI ≠ 0) (hITU : h_ITU ≠ 0) :
    ‖incidentMatrix h_BI h_ITU‖ = Real.sqrt 2 := by
  refine norm_matrix_fin_two_eq_sqrt_two _ ?_ ?_
  · rw [incidentMatrix_col_zero, norm_normalizeVec hBI]
  · rw [incidentMatrix_col_one, norm_normalizeVec hITU]

end TargetAndIncident

/-! ### 2. Rectangular Singular-Value Matrices and Aligned SVD -/

section AlignedSVD

/-- Rectangular `ι × 2` singular-value matrix $\mathbf{\Sigma}_{\mathbf{X}}$, placing
`σ 0, σ 1` along the positions indexed by `e : ι ≃ Fin (Fintype.card ι)` (valid for every
finite `ι`, including `Fintype.card ι ≤ 1`). -/
noncomputable def rectDiagLeft {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) (σ : Fin 2 → ℝ) : Matrix ι (Fin 2) ℂ :=
  Matrix.of fun (i : ι) (j : Fin 2) ↦ if (e i : ℕ) = (j : ℕ) then (σ j : ℂ) else 0

/-- Definitional unfolding of `rectDiagLeft`. -/
theorem rectDiagLeft_def {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) (σ : Fin 2 → ℝ) :
    rectDiagLeft e σ =
      Matrix.of fun (i : ι) (j : Fin 2) ↦ if (e i : ℕ) = (j : ℕ) then (σ j : ℂ) else 0 := by
  rfl

/-- Entrywise evaluation of `rectDiagLeft`. -/
@[simp, grind =]
theorem rectDiagLeft_apply {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) (σ : Fin 2 → ℝ) (i : ι) (j : Fin 2) :
    rectDiagLeft e σ i j = if (e i : ℕ) = (j : ℕ) then (σ j : ℂ) else 0 := by
  rfl

/-- Rectangular `2 × ι` singular-value matrix $\mathbf{\Sigma}_{\mathbf{Y}}$, placing
`σ 0, σ 1` along the positions indexed by `e : ι ≃ Fin (Fintype.card ι)`. -/
noncomputable def rectDiagRight {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) (σ : Fin 2 → ℝ) : Matrix (Fin 2) ι ℂ :=
  Matrix.of fun (j : Fin 2) (i : ι) ↦ if (j : ℕ) = (e i : ℕ) then (σ j : ℂ) else 0

/-- Definitional unfolding of `rectDiagRight`. -/
theorem rectDiagRight_def {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) (σ : Fin 2 → ℝ) :
    rectDiagRight e σ =
      Matrix.of fun (j : Fin 2) (i : ι) ↦ if (j : ℕ) = (e i : ℕ) then (σ j : ℂ) else 0 := by
  rfl

/-- Entrywise evaluation of `rectDiagRight`. -/
@[simp, grind =]
theorem rectDiagRight_apply {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) (σ : Fin 2 → ℝ) (j : Fin 2) (i : ι) :
    rectDiagRight e σ j i = if (j : ℕ) = (e i : ℕ) then (σ j : ℂ) else 0 := by
  rfl

/-- Multiplying rectangular singular-value matrices `rectDiagLeft e σ_X * rectDiagRight e σ_Y`
yields the diagonal `ι × ι` matrix with entries `σ_X k * σ_Y k` at `(e i : ℕ) = k < 2` and `0`
elsewhere. -/
theorem rectDiagLeft_mul_rectDiagRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) (σ_X σ_Y : Fin 2 → ℝ) :
    rectDiagLeft e σ_X * rectDiagRight e σ_Y =
      Matrix.diagonal (fun i ↦
        if h : (e i : ℕ) < 2 then (σ_X ⟨e i, h⟩ * σ_Y ⟨e i, h⟩ : ℂ) else 0) := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, rectDiagLeft_apply, rectDiagRight_apply, Matrix.diagonal_apply]
  rcases eq_or_ne i₁ i₂ with rfl | hne
  · by_cases h : (e i₁ : ℕ) < 2
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      let j₀ : Fin 2 := ⟨e i₁, h⟩
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hj
        have hval : (e i₁ : ℕ) ≠ (j : ℕ) := fun heq ↦ hj (Fin.ext heq.symm)
        simp [hval]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hval : (e i₁ : ℕ) ≠ (j : ℕ) := fun heq ↦ h (heq ▸ j.isLt)
        simp [hval]
  · simp only [hne, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : (e i₁ : ℕ) = (j : ℕ)
      · have hne2 : (j : ℕ) ≠ (e i₂ : ℕ) := fun heq ↦
          hne (e.injective (Fin.ext (hj.trans heq)))
        simp [hj, hne2]
      · simp [hj]

/-- Aligned singular-value decompositions of `X : Matrix ι (Fin 2) ℂ` and
`YH : Matrix (Fin 2) ι ℂ` sharing the same inner unitary factor `V_bar ∈ U(2)`, Eq. (57). -/
def IsAlignedSVD {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι (Fin 2) ℂ) (YH : Matrix (Fin 2) ι ℂ) : Prop :=
  ∃ (e : ι ≃ Fin (Fintype.card ι)) (U_X V_Y : Matrix.unitaryGroup ι ℂ)
    (V_bar : Matrix.unitaryGroup (Fin 2) ℂ),
    X = (U_X : Matrix ι ι ℂ) *
      rectDiagLeft e (fun k ↦ X.toEuclideanLin.singularValues k) *
      (V_bar : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∧
    YH = (V_bar : Matrix (Fin 2) (Fin 2) ℂ) *
      rectDiagRight e (fun k ↦ YH.toEuclideanLin.singularValues k) *
      (V_Y : Matrix ι ι ℂ)ᴴ

/-- Definitional unfolding of `IsAlignedSVD`. -/
theorem isAlignedSVD_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι (Fin 2) ℂ) (YH : Matrix (Fin 2) ι ℂ) :
    IsAlignedSVD X YH ↔
      ∃ (e : ι ≃ Fin (Fintype.card ι)) (U_X V_Y : Matrix.unitaryGroup ι ℂ)
        (V_bar : Matrix.unitaryGroup (Fin 2) ℂ),
        X = (U_X : Matrix ι ι ℂ) *
          rectDiagLeft e (fun k ↦ X.toEuclideanLin.singularValues k) *
          (V_bar : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∧
        YH = (V_bar : Matrix (Fin 2) (Fin 2) ℂ) *
          rectDiagRight e (fun k ↦ YH.toEuclideanLin.singularValues k) *
          (V_Y : Matrix ι ι ℂ)ᴴ :=
  Iff.rfl

end AlignedSVD

/-! ### 3. Proposition 1 and Appendix -/

section Proposition1

/-- **Proposition 1, Property 1 (global minimum characterization)**: minimizing
`‖X - Θ * Y‖ ^ 2` over unitary `Θ ∈ U(ι)` achieves `‖Y‖ ^ 2 + ‖X‖ ^ 2 - 2 * ‖X * Yᴴ‖₁`. -/
theorem prop1_property1_isLeast {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (X Y : Matrix ι κ ℂ) :
    IsLeast ((fun Θ : Matrix ι ι ℂ ↦ ‖X - Θ * Y‖ ^ 2) ''
        (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)))
      (‖Y‖ ^ 2 + ‖X‖ ^ 2 - 2 * Matrix.schattenNorm 1 (X * Yᴴ)) := by
  have himg : ((fun Θ : Matrix ι ι ℂ ↦ ‖X - Θ * Y‖ ^ 2) ''
        (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) =
      ((fun Θ : Matrix ι ι ℂ ↦ ‖Θ * Y - X‖ ^ 2) ''
        (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) := by
    ext t; simp only [Set.mem_image, norm_sub_rev]
  rw [himg]
  exact PaperLib.Matrix.isLeast_frobenius_sub_unitary_mul_sq Y X

/-- **Proposition 1, Property 1 (attainment via SVD, Eq. (42))**: for any unitary SVD
`X * Yᴴ = U * diagonal σ * Vᴴ` (`σ ≥ 0`), `Θ_NR = U * star V = U * Vᴴ` attains the global
minimum of `‖X - Θ * Y‖ ^ 2` and `Matrix.schattenNorm 1 (X * Yᴴ) = ∑ i, σ i`. -/
theorem prop1_property1_attained {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (X Y : Matrix ι κ ℂ) {U V : Matrix.unitaryGroup ι ℂ} {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : X * Yᴴ = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix ι ι ℂ)ᴴ) :
    let Θ_NR : Matrix.unitaryGroup ι ℂ := U * star V
    ‖X - (Θ_NR : Matrix ι ι ℂ) * Y‖ ^ 2 =
      ‖Y‖ ^ 2 + ‖X‖ ^ 2 - 2 * Matrix.schattenNorm 1 (X * Yᴴ) ∧
    Matrix.schattenNorm 1 (X * Yᴴ) = ∑ i, σ i := by
  refine ⟨?_, PaperLib.Matrix.schattenNorm_one_of_unitary_svd hSVD hσ⟩
  rw [norm_sub_rev]
  exact PaperLib.Matrix.frobenius_sub_unitary_mul_sq_eq_of_svd Y X hσ hSVD

/-- **Proposition 1, Property 2 (Eq. (43))**: when `‖X‖ = √2` and `‖Y‖ = √2`, the global
Procrustes minimum over `U(ι)` equals `4 - 2 * Matrix.schattenNorm 1 (X * Yᴴ)`. -/
theorem prop1_property2_global_min {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {X Y : Matrix ι κ ℂ} (hX : ‖X‖ = Real.sqrt 2) (hY : ‖Y‖ = Real.sqrt 2) :
    IsLeast ((fun Θ : Matrix ι ι ℂ ↦ ‖X - Θ * Y‖ ^ 2) ''
        (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)))
      (4 - 2 * Matrix.schattenNorm 1 (X * Yᴴ)) := by
  have h := prop1_property1_isLeast X Y
  rwa [hX, hY, Real.sq_sqrt (by norm_num), show (2 : ℝ) + 2 = 4 by norm_num] at h

private lemma singularValues_finTwo_right_eq_zero_of_le {ι : Type*} [Fintype ι]
    (A : Matrix ι (Fin 2) ℂ) {k : ℕ} (hk : 2 ≤ k) :
    A.toEuclideanLin.singularValues k = 0 :=
  A.toEuclideanLin.singularValues_of_finrank_le (by rw [finrank_euclideanSpace_fin]; exact hk)

private lemma singularValues_conjTranspose_finTwo_eq_zero_of_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] (B : Matrix ι (Fin 2) ℂ) {k : ℕ} (hk : Fintype.card ι ≤ k) :
    Bᴴ.toEuclideanLin.singularValues k = 0 :=
  Bᴴ.toEuclideanLin.singularValues_of_finrank_le (by rw [finrank_euclideanSpace]; exact hk)

private lemma sum_card_mul_singularValues_finTwo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι (Fin 2) ℂ) :
    ∑ i : Fin (Fintype.card ι),
        X.toEuclideanLin.singularValues i * Yᴴ.toEuclideanLin.singularValues i =
      X.toEuclideanLin.singularValues 0 * Yᴴ.toEuclideanLin.singularValues 0 +
      X.toEuclideanLin.singularValues 1 * Yᴴ.toEuclideanLin.singularValues 1 := by
  let f : ℕ → ℝ := fun k ↦
    X.toEuclideanLin.singularValues k * Yᴴ.toEuclideanLin.singularValues k
  have hf_two : ∀ k, 2 ≤ k → f k = 0 := fun k hk ↦ by
    simp only [f, Matrix.singularValues_toEuclideanLin_conjTranspose,
      singularValues_finTwo_right_eq_zero_of_le Y hk, mul_zero]
  have hf_card : ∀ k, Fintype.card ι ≤ k → f k = 0 := fun k hk ↦ by
    simp only [f, singularValues_conjTranspose_finTwo_eq_zero_of_le Y hk, mul_zero]
  change ∑ i : Fin (Fintype.card ι), f i = f 0 + f 1
  rw [Fin.sum_univ_eq_sum_range]
  have h1 : ∑ k ∈ Finset.range (Fintype.card ι), f k =
      ∑ k ∈ Finset.range (max 2 (Fintype.card ι)), f k :=
    Finset.sum_subset (Finset.range_mono (le_max_right 2 _)) fun k _ hnk ↦
      hf_card k (not_lt.mp (Finset.mem_range.not.mp hnk))
  have h2 : ∑ k ∈ Finset.range 2, f k =
      ∑ k ∈ Finset.range (max 2 (Fintype.card ι)), f k :=
    Finset.sum_subset (Finset.range_mono (le_max_left 2 _)) fun k _ hnk ↦
      hf_two k (not_lt.mp (Finset.mem_range.not.mp hnk))
  rw [h1, ← h2, Finset.sum_range_succ, Finset.sum_range_one]

/-- **Proposition 1, Property 3 (inequality Eq. (44))**: the nuclear norm of `X * Yᴴ` is at
most `σ_{X,0} σ_{Y,0} + σ_{X,1} σ_{Y,1}`. -/
theorem prop1_property3_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι (Fin 2) ℂ) :
    Matrix.schattenNorm 1 (X * Yᴴ) ≤
      X.toEuclideanLin.singularValues 0 * Yᴴ.toEuclideanLin.singularValues 0 +
      X.toEuclideanLin.singularValues 1 * Yᴴ.toEuclideanLin.singularValues 1 := by
  have hmono : MonotoneOn (fun x : ℝ ↦ x * deriv id x) (Set.Ioi 0) := by
    intro x _ y _ hxy
    simpa [deriv_id'] using hxy
  have hle := Matrix.sum_map_singularValues_mul_conjTranspose_le X Y (Fintype.card ι)
    continuousOn_id differentiableOn_id hmono
  simp only [id_eq] at hle
  rw [Matrix.schattenNorm_one]
  refine hle.trans_eq ?_
  simpa only [Matrix.singularValues_toEuclideanLin_conjTranspose] using
    sum_card_mul_singularValues_finTwo X Y

/-- **Proposition 1, Property 3 (equality under aligned singular vectors)**: when
`IsAlignedSVD X Yᴴ`, equality holds in Eq. (44). -/
theorem prop1_property3_eq_of_isAlignedSVD {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι (Fin 2) ℂ} (halign : IsAlignedSVD X Yᴴ) :
    Matrix.schattenNorm 1 (X * Yᴴ) =
      X.toEuclideanLin.singularValues 0 * Yᴴ.toEuclideanLin.singularValues 0 +
      X.toEuclideanLin.singularValues 1 * Yᴴ.toEuclideanLin.singularValues 1 := by
  obtain ⟨e, U_X, V_Y, V_bar, hX, hYH⟩ := halign
  let σ_X : Fin 2 → ℝ := fun k ↦ X.toEuclideanLin.singularValues k
  let σ_Y : Fin 2 → ℝ := fun k ↦ Yᴴ.toEuclideanLin.singularValues k
  let σ : ι → ℝ := fun i ↦ if h : (e i : ℕ) < 2 then σ_X ⟨e i, h⟩ * σ_Y ⟨e i, h⟩ else 0
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i ↦ by
    dsimp [σ]
    split_ifs
    · exact mul_nonneg (X.toEuclideanLin.singularValues_nonneg _)
        (Yᴴ.toEuclideanLin.singularValues_nonneg _)
    · exact le_rfl
  have hV_bar : (V_bar : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V_bar : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V_bar.2
  have hSVD : X * Yᴴ = (U_X : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
      (V_Y : Matrix ι ι ℂ)ᴴ := by
    calc X * Yᴴ
        = ((U_X : Matrix ι ι ℂ) * rectDiagLeft e σ_X *
            ((V_bar : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V_bar : Matrix (Fin 2) (Fin 2) ℂ)) *
            rectDiagRight e σ_Y * (V_Y : Matrix ι ι ℂ)ᴴ) := by
          conv_lhs => rw [hX, hYH]
          simp only [Matrix.mul_assoc]; rfl
      _ = (U_X : Matrix ι ι ℂ) * (rectDiagLeft e σ_X * rectDiagRight e σ_Y) *
            (V_Y : Matrix ι ι ℂ)ᴴ := by
          rw [hV_bar, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U_X : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
            (V_Y : Matrix ι ι ℂ)ᴴ := by
          rw [rectDiagLeft_mul_rectDiagRight]
          congr 3; funext i
          by_cases h : (e i : ℕ) < 2 <;>
            simp only [σ, h, ↓reduceDIte, Complex.ofReal_mul, Complex.ofReal_zero]
  refine (PaperLib.Matrix.schattenNorm_one_of_unitary_svd hSVD hσ_nonneg).trans ?_
  have hsum : ∑ i : ι, σ i =
      ∑ k : Fin (Fintype.card ι),
        (X.toEuclideanLin.singularValues k * Yᴴ.toEuclideanLin.singularValues k) := by
    rw [Fintype.sum_equiv e _ (fun k : Fin (Fintype.card ι) ↦
        X.toEuclideanLin.singularValues k * Yᴴ.toEuclideanLin.singularValues k)]
    intro i
    dsimp [σ]
    split_ifs with h
    · simp [σ_X, σ_Y]
    · have hk : 2 ≤ (e i : ℕ) := not_lt.mp h
      rw [Matrix.singularValues_toEuclideanLin_conjTranspose,
        singularValues_finTwo_right_eq_zero_of_le Y hk, mul_zero]
  change ∑ i : ι, σ i = _
  rw [hsum]
  exact sum_card_mul_singularValues_finTwo X Y

/-- **Proposition 1, Property 4 / Appendix (singular-value normalization)**:
from `‖X‖ = √2` and `‖Y‖ = √2`, both pairs of singular values satisfy `σ₀² + σ₁² = 2` and
`1 ≤ σ₀ ≤ √2`. -/
theorem prop1_property4_sum_sq_eq_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι (Fin 2) ℂ} (hX : ‖X‖ = Real.sqrt 2) (hY : ‖Y‖ = Real.sqrt 2) :
    X.toEuclideanLin.singularValues 0 ^ 2 + X.toEuclideanLin.singularValues 1 ^ 2 = 2 ∧
    Yᴴ.toEuclideanLin.singularValues 0 ^ 2 + Yᴴ.toEuclideanLin.singularValues 1 ^ 2 = 2 ∧
    (1 ≤ X.toEuclideanLin.singularValues 0 ∧
      X.toEuclideanLin.singularValues 0 ≤ Real.sqrt 2) ∧
    (1 ≤ Yᴴ.toEuclideanLin.singularValues 0 ∧
      Yᴴ.toEuclideanLin.singularValues 0 ≤ Real.sqrt 2) := by
  have hsumX : X.toEuclideanLin.singularValues 0 ^ 2 +
      X.toEuclideanLin.singularValues 1 ^ 2 = 2 := by
    have h := Matrix.frobenius_norm_sq_eq_sum_sq_singularValues X
    rw [hX, Real.sq_sqrt (by norm_num), Fintype.card_fin, Fin.sum_univ_two] at h
    simpa only [Fin.val_zero, Fin.val_one] using h.symm
  have hsumY : Yᴴ.toEuclideanLin.singularValues 0 ^ 2 +
      Yᴴ.toEuclideanLin.singularValues 1 ^ 2 = 2 := by
    have h := Matrix.frobenius_norm_sq_eq_sum_sq_singularValues Y
    rw [hY, Real.sq_sqrt (by norm_num), Fintype.card_fin, Fin.sum_univ_two] at h
    simpa only [Fin.val_zero, Fin.val_one, Matrix.singularValues_toEuclideanLin_conjTranspose]
      using h.symm
  have hbounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) (hsq : a ^ 2 + b ^ 2 = 2) :
      1 ≤ a ∧ a ≤ Real.sqrt 2 := by
    have h1sq : 1 ≤ a ^ 2 := by nlinarith only [hb, hba, hsq]
    exact ⟨by nlinarith only [ha, h1sq], Real.le_sqrt_of_sq_le (by nlinarith only [hb, hsq])⟩
  refine ⟨hsumX, hsumY,
    hbounds (X.toEuclideanLin.singularValues_nonneg 0) (X.toEuclideanLin.singularValues_nonneg 1)
      (X.toEuclideanLin.singularValues_antitone zero_le_one) hsumX,
    hbounds (Yᴴ.toEuclideanLin.singularValues_nonneg 0)
      (Yᴴ.toEuclideanLin.singularValues_nonneg 1)
      (Yᴴ.toEuclideanLin.singularValues_antitone zero_le_one) hsumY⟩

private lemma real_two_sv_bounds_and_eq {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 1 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 1 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (hsumA : a₀ ^ 2 + a₁ ^ 2 = 2) (hsumB : b₀ ^ 2 + b₁ ^ 2 = 2) :
    (Real.sqrt 2 ≤ a₀ * b₀ + a₁ * b₁ ∧ a₀ * b₀ + a₁ * b₁ ≤ 2) ∧
    (a₀ * b₀ + a₁ * b₁ = 2 ↔ a₀ = b₀ ∧ a₁ = b₁) ∧
    (a₀ * b₀ + a₁ * b₁ = Real.sqrt 2 ↔
      (a₀ = 1 ∧ b₀ = Real.sqrt 2) ∨ (b₀ = 1 ∧ a₀ = Real.sqrt 2)) := by
  have hS_nn : 0 ≤ a₀ * b₀ + a₁ * b₁ := by positivity
  have hid_up : 2 * (2 - (a₀ * b₀ + a₁ * b₁)) = (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 :=
    calc 2 * (2 - (a₀ * b₀ + a₁ * b₁))
        = (a₀ ^ 2 + a₁ ^ 2) + (b₀ ^ 2 + b₁ ^ 2) - 2 * (a₀ * b₀ + a₁ * b₁) := by
          rw [hsumA, hsumB]; ring
      _ = (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 := by ring
  have ha1_eq : a₁ ^ 2 = 2 - a₀ ^ 2 := by linarith
  have hb1_eq : b₁ ^ 2 = 2 - b₀ ^ 2 := by linarith
  have hid_lo : (a₀ * b₀ + a₁ * b₁) ^ 2 - 2 =
      2 * ((a₀ ^ 2 - 1) * (b₀ ^ 2 - 1)) + 2 * (a₀ * b₀ * a₁ * b₁) :=
    calc (a₀ * b₀ + a₁ * b₁) ^ 2 - 2
        = a₀ ^ 2 * b₀ ^ 2 + a₁ ^ 2 * b₁ ^ 2 + 2 * (a₀ * b₀ * a₁ * b₁) - 2 := by ring
      _ = a₀ ^ 2 * b₀ ^ 2 + (2 - a₀ ^ 2) * (2 - b₀ ^ 2) + 2 * (a₀ * b₀ * a₁ * b₁) - 2 := by
          rw [ha1_eq, hb1_eq]
      _ = 2 * ((a₀ ^ 2 - 1) * (b₀ ^ 2 - 1)) + 2 * (a₀ * b₀ * a₁ * b₁) := by ring
  have hprod_nn : 0 ≤ (a₀ ^ 2 - 1) * (b₀ ^ 2 - 1) :=
    mul_nonneg (by nlinarith only [ha₀]) (by nlinarith only [hb₀])
  have hcross_nn : 0 ≤ a₀ * b₀ * a₁ * b₁ := by positivity
  refine ⟨⟨Real.sqrt_le_iff.mpr ⟨hS_nn, by linarith⟩,
      by linarith [hid_up, sq_nonneg (a₀ - b₀), sq_nonneg (a₁ - b₁)]⟩,
    ⟨fun heq ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩, ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hsum_sq : (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 = 0 := by linarith
    have h0sq : (a₀ - b₀) ^ 2 = 0 := by linarith [sq_nonneg (a₀ - b₀), sq_nonneg (a₁ - b₁)]
    have h1sq : (a₁ - b₁) ^ 2 = 0 := by linarith [sq_nonneg (a₀ - b₀), sq_nonneg (a₁ - b₁)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h0sq), sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)⟩
  · rw [h0, h1, ← sq, ← sq, hsumB]
  · have hsq : (a₀ * b₀ + a₁ * b₁) ^ 2 = 2 := by rw [heq, Real.sq_sqrt (by norm_num)]
    have hprod0 : (a₀ ^ 2 - 1) * (b₀ ^ 2 - 1) = 0 := by linarith
    have hcross0 : a₀ * b₀ * a₁ * b₁ = 0 := by linarith
    have ha1b1 : a₁ = 0 ∨ b₁ = 0 := by
      rcases mul_eq_zero.mp hcross0 with h | hb
      · rcases mul_eq_zero.mp h with h' | ha
        · exfalso; rcases mul_eq_zero.mp h' with ha0 | hb0 <;> linarith
        · exact Or.inl ha
      · exact Or.inr hb
    rcases mul_eq_zero.mp hprod0 with ha0_sq | hb0_sq
    · have ha0_one : a₀ = 1 := by nlinarith only [ha₀, ha0_sq]
      have ha1_one : a₁ = 1 := by nlinarith only [ha₁, ha0_one, hsumA]
      have hb1_zero : b₁ = 0 := ha1b1.resolve_left (by linarith)
      have hb0_sq : b₀ ^ 2 = 2 := by
        rw [hb1_zero, zero_pow two_ne_zero, add_zero] at hsumB; exact hsumB
      exact Or.inl ⟨ha0_one, by rw [← Real.sqrt_sq (by linarith : 0 ≤ b₀), hb0_sq]⟩
    · have hb0_one : b₀ = 1 := by nlinarith only [hb₀, hb0_sq]
      have hb1_one : b₁ = 1 := by nlinarith only [hb₁, hb0_one, hsumB]
      have ha1_zero : a₁ = 0 := ha1b1.resolve_right (by linarith)
      have ha0_sq : a₀ ^ 2 = 2 := by
        rw [ha1_zero, zero_pow two_ne_zero, add_zero] at hsumA; exact hsumA
      exact Or.inr ⟨hb0_one, by rw [← Real.sqrt_sq (by linarith : 0 ≤ a₀), ha0_sq]⟩
  · rintro (⟨ha0, hb0⟩ | ⟨hb0, ha0⟩)
    · have hb1_sq : b₁ ^ 2 = 0 := by rw [hb0, Real.sq_sqrt (by norm_num)] at hsumB; linarith
      rw [ha0, hb0, sq_eq_zero_iff.mp hb1_sq, mul_zero, add_zero, one_mul]
    · have ha1_sq : a₁ ^ 2 = 0 := by rw [ha0, Real.sq_sqrt (by norm_num)] at hsumA; linarith
      rw [ha0, hb0, sq_eq_zero_iff.mp ha1_sq, zero_mul, add_zero, mul_one]

/-- **Proposition 1, Property 4 (Eq. (45) bounds)**:
`√2 ≤ σ_{X,0} σ_{Y,0} + σ_{X,1} σ_{Y,1} ≤ 2` whenever `‖X‖ = √2` and `‖Y‖ = √2`. -/
theorem prop1_property4_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι (Fin 2) ℂ} (hX : ‖X‖ = Real.sqrt 2) (hY : ‖Y‖ = Real.sqrt 2) :
    Real.sqrt 2 ≤
      X.toEuclideanLin.singularValues 0 * Yᴴ.toEuclideanLin.singularValues 0 +
      X.toEuclideanLin.singularValues 1 * Yᴴ.toEuclideanLin.singularValues 1 ∧
    X.toEuclideanLin.singularValues 0 * Yᴴ.toEuclideanLin.singularValues 0 +
      X.toEuclideanLin.singularValues 1 * Yᴴ.toEuclideanLin.singularValues 1 ≤ 2 := by
  obtain ⟨hsumX, hsumY, ⟨hX0, _⟩, ⟨hY0, _⟩⟩ := prop1_property4_sum_sq_eq_two hX hY
  exact (real_two_sv_bounds_and_eq hX0 (X.toEuclideanLin.singularValues_nonneg 1) hY0
    (Yᴴ.toEuclideanLin.singularValues_nonneg 1) hsumX hsumY).1

/-- **Proposition 1, Property 4 (upper equality (d))**:
`σ_{X,0} σ_{Y,0} + σ_{X,1} σ_{Y,1} = 2 ↔ σ_{X,0} = σ_{Y,0} ∧ σ_{X,1} = σ_{Y,1}` whenever
`‖X‖ = √2` and `‖Y‖ = √2`. -/
theorem prop1_property4_upper_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι (Fin 2) ℂ} (hX : ‖X‖ = Real.sqrt 2) (hY : ‖Y‖ = Real.sqrt 2) :
    X.toEuclideanLin.singularValues 0 * Yᴴ.toEuclideanLin.singularValues 0 +
        X.toEuclideanLin.singularValues 1 * Yᴴ.toEuclideanLin.singularValues 1 = 2 ↔
      X.toEuclideanLin.singularValues 0 = Yᴴ.toEuclideanLin.singularValues 0 ∧
      X.toEuclideanLin.singularValues 1 = Yᴴ.toEuclideanLin.singularValues 1 := by
  obtain ⟨hsumX, hsumY, ⟨hX0, _⟩, ⟨hY0, _⟩⟩ := prop1_property4_sum_sq_eq_two hX hY
  exact (real_two_sv_bounds_and_eq hX0 (X.toEuclideanLin.singularValues_nonneg 1) hY0
    (Yᴴ.toEuclideanLin.singularValues_nonneg 1) hsumX hsumY).2.1

/-- **Proposition 1, Property 4 (lower equality (c))**:
`σ_{X,0} σ_{Y,0} + σ_{X,1} σ_{Y,1} = √2 ↔ (σ_{X,0} = 1 ∧ σ_{Y,0} = √2) ∨
(σ_{Y,0} = 1 ∧ σ_{X,0} = √2)` whenever `‖X‖ = √2` and `‖Y‖ = √2`. -/
theorem prop1_property4_lower_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι (Fin 2) ℂ} (hX : ‖X‖ = Real.sqrt 2) (hY : ‖Y‖ = Real.sqrt 2) :
    X.toEuclideanLin.singularValues 0 * Yᴴ.toEuclideanLin.singularValues 0 +
        X.toEuclideanLin.singularValues 1 * Yᴴ.toEuclideanLin.singularValues 1 = Real.sqrt 2 ↔
      (X.toEuclideanLin.singularValues 0 = 1 ∧
        Yᴴ.toEuclideanLin.singularValues 0 = Real.sqrt 2) ∨
      (Yᴴ.toEuclideanLin.singularValues 0 = 1 ∧
        X.toEuclideanLin.singularValues 0 = Real.sqrt 2) := by
  obtain ⟨hsumX, hsumY, ⟨hX0, _⟩, ⟨hY0, _⟩⟩ := prop1_property4_sum_sq_eq_two hX hY
  exact (real_two_sv_bounds_and_eq hX0 (X.toEuclideanLin.singularValues_nonneg 1) hY0
    (Yᴴ.toEuclideanLin.singularValues_nonneg 1) hsumX hsumY).2.2

end Proposition1

/-! ### 4. Corollary 1: Simultaneous Optimality via Non-Reciprocal Procrustes -/

section Corollary1

private lemma mul_eq_of_aligned_and_eq_sv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι (Fin 2) ℂ} (hXnorm : ‖X‖ = Real.sqrt 2) (hYnorm : ‖Y‖ = Real.sqrt 2)
    (halign : IsAlignedSVD X Yᴴ)
    (heq : ∀ k : Fin 2, X.toEuclideanLin.singularValues k = Yᴴ.toEuclideanLin.singularValues k)
    {U V : Matrix.unitaryGroup ι ℂ} {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : X * Yᴴ = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix ι ι ℂ)ᴴ) :
    X = ((U * star V : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * Y := by
  have hsum := prop1_property4_sum_sq_eq_two hXnorm hYnorm
  have h0 : X.toEuclideanLin.singularValues 0 = Yᴴ.toEuclideanLin.singularValues 0 := by
    simpa only [Fin.val_zero] using heq 0
  have h1 : X.toEuclideanLin.singularValues 1 = Yᴴ.toEuclideanLin.singularValues 1 := by
    simpa only [Fin.val_one] using heq 1
  have hschatten : Matrix.schattenNorm 1 (X * Yᴴ) = 2 := by
    rw [prop1_property3_eq_of_isAlignedSVD halign, ← h0, ← h1, ← sq, ← sq, hsum.1]
  have hatt := (prop1_property1_attained X Y hσ hSVD).1
  rw [hXnorm, hYnorm, Real.sq_sqrt (by norm_num), hschatten] at hatt
  have hzero : ‖X - ((U * star V : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * Y‖ = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma mul_col_eq_mulVec_col {ι κ ν : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ ν ℂ) (j : ν) :
    (A * B).col j = A *ᵥ B.col j := by
  ext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- **Corollary 1 (structural scattering)**: when `X = targetMatrixSS h_RDI h_BI h_ITU` and
`Yᴴ = (incidentMatrix h_BI h_ITU)ᴴ` have aligned singular vectors and identical singular values,
`Θ_NR := U * star V` from any SVD of `X * Yᴴ` satisfies `X = Θ_NR * Y` and simultaneously
achieves `maxStrengthSS_D` and `maxStrengthSS_U`. -/
theorem corollary1_ss {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_RDI h_BI h_ITU : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0) (hITU : h_ITU ≠ 0)
    (halign : IsAlignedSVD (targetMatrixSS h_RDI h_BI h_ITU) (incidentMatrix h_BI h_ITU)ᴴ)
    (heq : ∀ k : Fin 2,
      (targetMatrixSS h_RDI h_BI h_ITU).toEuclideanLin.singularValues k =
      (incidentMatrix h_BI h_ITU)ᴴ.toEuclideanLin.singularValues k)
    {U V : Matrix.unitaryGroup ι ℂ} {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : targetMatrixSS h_RDI h_BI h_ITU * (incidentMatrix h_BI h_ITU)ᴴ =
      (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * (V : Matrix ι ι ℂ)ᴴ) :
    let Θ_NR : Matrix.unitaryGroup ι ℂ := U * star V
    targetMatrixSS h_RDI h_BI h_ITU =
      (Θ_NR : Matrix ι ι ℂ) * incidentMatrix h_BI h_ITU ∧
    strengthSS_D h_RDI h_BI (Θ_NR : Matrix ι ι ℂ) = maxStrengthSS_D h_RDI h_BI ∧
    strengthSS_U h_BI h_ITU (Θ_NR : Matrix ι ι ℂ) = maxStrengthSS_U h_BI h_ITU := by
  intro Θ_NR
  have hXY := mul_eq_of_aligned_and_eq_sv
    (norm_targetMatrixSS hRDI hBI h_ITU) (norm_incidentMatrix hBI hITU) halign heq hσ hSVD
  have hcol0 := congrArg (fun M : Matrix ι (Fin 2) ℂ ↦ M.col 0) hXY
  have hcol1 := congrArg (fun M : Matrix ι (Fin 2) ℂ ↦ M.col 1) hXY
  rw [targetMatrixSS_col_zero, mul_col_eq_mulVec_col, incidentMatrix_col_zero] at hcol0
  rw [targetMatrixSS_col_one, mul_col_eq_mulVec_col, incidentMatrix_col_one] at hcol1
  exact ⟨hXY, strengthSS_D_eq_maxStrengthSS_D_of_cond hRDI hBI hcol0,
    strengthSS_U_eq_maxStrengthSS_U_of_cond hBI hITU hcol1⟩

/-- **Corollary 1 (no structural scattering)**: when `X = targetMatrixNoSS h_RDI h_BI` and
`Yᴴ = (incidentMatrix h_BI h_ITU)ᴴ` have aligned singular vectors and identical singular values,
`Θ_NR := U * star V` from any SVD of `X * Yᴴ` satisfies `X = Θ_NR * Y` and simultaneously
achieves `maxStrengthNoSS_D` and `maxStrengthNoSS_U`. -/
theorem corollary1_noSS {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_RDI h_BI h_ITU : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0) (hITU : h_ITU ≠ 0)
    (halign : IsAlignedSVD (targetMatrixNoSS h_RDI h_BI) (incidentMatrix h_BI h_ITU)ᴴ)
    (heq : ∀ k : Fin 2,
      (targetMatrixNoSS h_RDI h_BI).toEuclideanLin.singularValues k =
      (incidentMatrix h_BI h_ITU)ᴴ.toEuclideanLin.singularValues k)
    {U V : Matrix.unitaryGroup ι ℂ} {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : targetMatrixNoSS h_RDI h_BI * (incidentMatrix h_BI h_ITU)ᴴ =
      (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * (V : Matrix ι ι ℂ)ᴴ) :
    let Θ_NR : Matrix.unitaryGroup ι ℂ := U * star V
    targetMatrixNoSS h_RDI h_BI =
      (Θ_NR : Matrix ι ι ℂ) * incidentMatrix h_BI h_ITU ∧
    strengthNoSS_D h_RDI h_BI (Θ_NR : Matrix ι ι ℂ) = maxStrengthNoSS_D h_RDI h_BI ∧
    strengthNoSS_U h_BI h_ITU (Θ_NR : Matrix ι ι ℂ) = maxStrengthNoSS_U h_BI h_ITU := by
  intro Θ_NR
  have hXY := mul_eq_of_aligned_and_eq_sv
    (norm_targetMatrixNoSS hRDI hBI) (norm_incidentMatrix hBI hITU) halign heq hσ hSVD
  have hcol0 := congrArg (fun M : Matrix ι (Fin 2) ℂ ↦ M.col 0) hXY
  have hcol1 := congrArg (fun M : Matrix ι (Fin 2) ℂ ↦ M.col 1) hXY
  rw [targetMatrixNoSS_col_zero, mul_col_eq_mulVec_col, incidentMatrix_col_zero] at hcol0
  rw [targetMatrixNoSS_col_one, mul_col_eq_mulVec_col, incidentMatrix_col_one] at hcol1
  exact ⟨hXY, strengthNoSS_D_eq_maxStrengthNoSS_D_of_cond hRDI hBI hcol0,
    strengthNoSS_U_eq_maxStrengthNoSS_U_of_cond hBI hITU hcol1⟩

end Corollary1

/-! ### 5. Remark 3 and Strict Non-Reciprocal Advantage Witness -/

section Remark3

/-- **Remark 3 (structural scattering)**: whenever a reciprocal (symmetric unitary) BD-RIS
simultaneously maximizes `strengthSS_D` and `strengthSS_U` (with nonzero direct links),
`targetMatrixSS h_RDI h_BI h_ITU = alphaU h_BI h_ITU • (incidentMatrix h_BI h_ITU).map star *
!![0, 1; 1, 0]` with `‖alphaU h_BI h_ITU‖ = 1`. -/
theorem remark3_eq_map_star_mul_swap_ss {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_RDI h_BI h_ITU : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0) (hITU : h_ITU ≠ 0)
    (hdotD : h_RDI ⬝ᵥ h_BI ≠ 0) (hdotU : h_BI ⬝ᵥ h_ITU ≠ 0)
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) (hsymm : Θ.IsSymm)
    (hD : strengthSS_D h_RDI h_BI Θ = maxStrengthSS_D h_RDI h_BI)
    (hU : strengthSS_U h_BI h_ITU Θ = maxStrengthSS_U h_BI h_ITU) :
    ‖alphaU h_BI h_ITU‖ = 1 ∧
    targetMatrixSS h_RDI h_BI h_ITU =
      alphaU h_BI h_ITU • (incidentMatrix h_BI h_ITU).map star *
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have heq := (exists_symm_unitary_maxStrengthSS_iff hRDI hBI hITU hdotD hdotU).mp
    ⟨Θ, hΘ, hsymm, hD, hU⟩
  refine ⟨by rw [alphaU_def, norm_phaseFactor], ?_⟩
  ext i j
  have hi := congrFun heq i
  simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul, Complex.star_def] at hi
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hi]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Remark 3 (no structural scattering)**: whenever a reciprocal (symmetric unitary) BD-RIS
simultaneously satisfies Eqs. (35) and (37), `targetMatrixNoSS h_RDI h_BI =
(1 : ℂ) • (incidentMatrix h_BI h_ITU).map star * !![0, 1; 1, 0]`. -/
theorem remark3_eq_map_star_mul_swap_noSS {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_RDI h_BI h_ITU : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0)
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) (hsymm : Θ.IsSymm)
    (hD : star (normalizeVec h_RDI) = Θ *ᵥ normalizeVec h_BI)
    (hU : star (normalizeVec h_BI) = Θ *ᵥ normalizeVec h_ITU) :
    ‖(1 : ℂ)‖ = 1 ∧
    targetMatrixNoSS h_RDI h_BI =
      (1 : ℂ) • (incidentMatrix h_BI h_ITU).map star *
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have heq := (exists_symm_unitary_condNoSS_iff hRDI hBI).mp ⟨Θ, hΘ, hsymm, hD, hU⟩
  refine ⟨norm_one, ?_⟩
  ext i j
  have hi := congrFun heq i
  simp only [Pi.star_apply, Complex.star_def] at hi
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hi]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma exists_unitary_mulVec_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Set ι} {v : ι → EuclideanSpace ℂ ι} (hv : Orthonormal ℂ (s.domRestrict v)) :
    ∃ U : Matrix.unitaryGroup ι ℂ,
      ∀ k ∈ s, (U : Matrix ι ι ℂ) *ᵥ Pi.single k 1 = WithLp.ofLp (v k) := by
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let std := EuclideanSpace.basisFun ι ℂ
  let U : Matrix.unitaryGroup ι ℂ :=
    ⟨std.toBasis.toMatrix b.toBasis, std.toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨U, fun k hk ↦ ?_⟩
  have h1 := Module.Basis.toMatrix_mulVec_repr b.toBasis std.toBasis (b k)
  have hrepr : b.toBasis.repr (b k) = Finsupp.single k 1 := b.toBasis.repr_self k
  have hcoe : ⇑(Finsupp.single k (1 : ℂ)) = Pi.single k 1 := by
    ext i; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hstd : ⇑(std.toBasis.repr (v k)) = WithLp.ofLp (v k) := rfl
  rw [hrepr, hcoe, hb k hk, hstd] at h1
  exact h1

private lemma exists_unitary_mul_rectDiagLeft_of_conjTranspose_mul_self
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι (Fin 2) ℂ) (σ : Fin 2 → ℝ) (hσ : ∀ j, 0 ≤ σ j) (hσ0 : 0 < σ 0)
    (hMM : Mᴴ * M = Matrix.diagonal (fun j : Fin 2 ↦ ((σ j ^ 2 : ℝ) : ℂ))) :
    ∃ U : Matrix.unitaryGroup ι ℂ,
      M = (U : Matrix ι ι ℂ) * rectDiagLeft (Fintype.equivFin ι) σ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcol_norm (j : Fin 2) : ‖WithLp.toLp 2 (M.col j)‖ = σ j := by
    refine (sq_eq_sq₀ (norm_nonneg _) (hσ j)).mp ?_
    have hjj := congrFun (congrFun hMM j) j
    rw [Matrix.diagonal_apply_eq] at hjj
    have hre := congrArg RCLike.re hjj
    rw [re_conjTranspose_mul_self_diag] at hre
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hre
  let u₀ : EuclideanSpace ℂ ι := ((σ 0 : ℂ)⁻¹) • WithLp.toLp 2 (M.col 0)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hσ0.le, hcol_norm 0,
      inv_mul_cancel₀ hσ0.ne']
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (not_lt.mp h0))
    have hnorm0 : ‖WithLp.toLp 2 (M.col 0)‖ = 0 := by
      rw [show WithLp.toLp 2 (M.col 0) = 0 from Subsingleton.elim _ _, norm_zero]
    linarith [hcol_norm 0]
  let i₀ : ι := e.symm ⟨0, hcard_pos⟩
  have hcol0_eq (U : Matrix.unitaryGroup ι ℂ)
      (hU : (U : Matrix ι ι ℂ) *ᵥ Pi.single i₀ 1 = WithLp.ofLp u₀) (i : ι) :
      M i 0 = ((U : Matrix ι ι ℂ) * rectDiagLeft e σ) i 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
    · simp only [rectDiagLeft_apply, Fin.val_zero, i₀, Equiv.apply_symm_apply, ↓reduceIte]
      have hi := congrFun hU i
      rw [Matrix.mulVec_single_one] at hi
      change (U : Matrix ι ι ℂ) i i₀ = (σ 0 : ℂ)⁻¹ * M i 0 at hi
      rw [hi, mul_right_comm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ0.ne'), one_mul]
    · intro k _ hki₀
      have hk0 : (e k : ℕ) ≠ 0 := fun h0 ↦ hki₀ (e.injective (Fin.ext (by simp [i₀, h0])))
      simp [hk0]
    · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
  rcases eq_or_lt_of_le (hσ 1) with hσ1_zero | hσ1_pos
  · have hcol1_zero : M.col 1 = 0 := by
      have hlp := norm_eq_zero.mp (by rw [hcol_norm 1, ← hσ1_zero])
      ext i; exact congrFun (congrArg WithLp.ofLp hlp) i
    obtain ⟨U, hU⟩ := exists_unitary_mulVec_of_orthonormal
      (s := ({i₀} : Set ι)) (v := fun _ ↦ u₀)
      ⟨fun _ ↦ hu₀_norm, fun ⟨_, ha⟩ ⟨_, hb⟩ hab ↦ by
        rcases ha with rfl; rcases hb with rfl; exact absurd rfl hab⟩
    refine ⟨U, ?_⟩
    change M = (U : Matrix ι ι ℂ) * rectDiagLeft e σ
    ext i j; fin_cases j <;> dsimp
    · exact hcol0_eq U (hU i₀ (Set.mem_singleton i₀)) i
    · rw [Matrix.mul_apply, show M i 1 = 0 from congrFun hcol1_zero i]
      exact (Finset.sum_eq_zero fun k _ ↦ by simp [← hσ1_zero]).symm
  · let u₁ : EuclideanSpace ℂ ι := ((σ 1 : ℂ)⁻¹) • WithLp.toLp 2 (M.col 1)
    have hu₁_norm : ‖u₁‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hσ1_pos.le, hcol_norm 1,
        inv_mul_cancel₀ hσ1_pos.ne']
    have hinner01 : ⟪u₀, u₁⟫_ℂ = 0 := by
      have h01 := congrFun (congrFun hMM 0) 1
      rw [Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1), Matrix.mul_apply] at h01
      have hdot : ⟪WithLp.toLp 2 (M.col 0), WithLp.toLp 2 (M.col 1)⟫_ℂ = 0 := by
        simpa [PiLp.inner_apply, RCLike.inner_apply', Matrix.conjTranspose_apply,
          Matrix.col_apply, mul_comm] using h01
      rw [inner_smul_left, inner_smul_right, hdot, mul_zero, mul_zero]
    have hinner10 : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hinner01, map_zero]
    have horth_pair : Orthonormal ℂ ![u₀, u₁] := by
      rw [orthonormal_iff_ite]
      intro a b; fin_cases a <;> fin_cases b <;>
        simp [hu₀_norm, hu₁_norm, hinner01, hinner10, inner_self_eq_norm_sq_to_K]
    have hcard_two : 2 ≤ Fintype.card ι := by
      have hle := horth_pair.linearIndependent.fintype_card_le_finrank
      rwa [Fintype.card_fin, finrank_euclideanSpace] at hle
    let i₁ : ι := e.symm ⟨1, hcard_two⟩
    have hne : i₀ ≠ i₁ := fun h ↦ by
      have h' := congrArg (fun i ↦ (e i : ℕ)) h
      simp [i₀, i₁] at h'
    let v : ι → EuclideanSpace ℂ ι := fun k ↦ if k = i₀ then u₀ else u₁
    have hv : Orthonormal ℂ (({i₀, i₁} : Set ι).domRestrict v) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ha⟩
        rcases ha with rfl | rfl
        · simpa [v] using hu₀_norm
        · simpa [v, hne.symm] using hu₁_norm
      · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        have hab' : a ≠ b := fun h ↦ hab (Subtype.ext h)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab'
        · simpa [v, hne.symm] using hinner01
        · simpa [v, hne.symm] using hinner10
        · exact absurd rfl hab'
    obtain ⟨U, hU⟩ := exists_unitary_mulVec_of_orthonormal hv
    refine ⟨U, ?_⟩
    change M = (U : Matrix ι ι ℂ) * rectDiagLeft e σ
    ext i j; fin_cases j <;> dsimp
    · exact hcol0_eq U (by simpa [v] using hU i₀ (Set.mem_insert i₀ _)) i
    · rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
      · simp only [rectDiagLeft_apply, Fin.val_one, i₁, Equiv.apply_symm_apply, ↓reduceIte]
        have hi := congrFun (hU i₁ (Set.mem_insert_of_mem i₀ (Set.mem_singleton i₁))) i
        have hv1 : v i₁ = u₁ := ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm
        rw [Matrix.mulVec_single_one, hv1] at hi
        change (U : Matrix ι ι ℂ) i i₁ = (σ 1 : ℂ)⁻¹ * M i 1 at hi
        rw [hi, mul_right_comm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ1_pos.ne'), one_mul]
      · intro k _ hki₁
        have hk1 : (e k : ℕ) ≠ 1 := fun h1 ↦ hki₁ (e.injective (Fin.ext (by simp [i₁, h1])))
        simp [hk1]
      · intro hi1; exact absurd (Finset.mem_univ i₁) hi1

/-- **Remark 3 (alignment and identical singular values)**: whenever `X = c • (Y.map star) *
!![0, 1; 1, 0]` with `‖c‖ = 1` and `Y` has unit-norm columns, we have `Xᴴ * X = Yᴴ * Y`,
identical singular values `σ_k(X) = σ_k(Yᴴ)`, and `IsAlignedSVD X Yᴴ`. -/
theorem remark3_alignedSVD_of_eq_map_star_mul_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι (Fin 2) ℂ} {c : ℂ} (hc : ‖c‖ = 1)
    (hY0 : ‖WithLp.toLp 2 (Y.col 0)‖ = 1) (hY1 : ‖WithLp.toLp 2 (Y.col 1)‖ = 1)
    (hXY : X = c • (Y.map star) * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) :
    Xᴴ * X = Yᴴ * Y ∧
      (∀ k : ℕ, X.toEuclideanLin.singularValues k = Yᴴ.toEuclideanLin.singularValues k) ∧
      IsAlignedSVD X Yᴴ := by
  let Γ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  have hYnorm : ‖Y‖ = Real.sqrt 2 := norm_matrix_fin_two_eq_sqrt_two Y hY0 hY1
  have hcol_norm (j : Fin 2) : (Yᴴ * Y) j j = 1 := by
    have hj : ‖WithLp.toLp 2 (Y.col j)‖ = 1 := by fin_cases j <;> assumption
    have hsq : ∑ i : ι, ‖Y i j‖ ^ 2 = 1 := by
      have h1 : ‖WithLp.toLp 2 (Y.col j)‖ ^ 2 = 1 := by rw [hj, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa only [Matrix.col_apply] using h1
    calc (Yᴴ * Y) j j = ∑ i : ι, star (Y i j) * Y i j := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = ∑ i : ι, ((‖Y i j‖ ^ 2 : ℝ) : ℂ) := Finset.sum_congr rfl fun i _ ↦ by
          rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]; rfl
      _ = ((∑ i : ι, ‖Y i j‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
      _ = 1 := by rw [hsq, Complex.ofReal_one]
  have hGram : Xᴴ * X = Yᴴ * Y := by
    have hcc : star c * c = 1 := by rw [RCLike.star_def, RCLike.conj_mul, hc]; norm_num
    have hX_eq : X = c • (Y.map star * Γ) := by rw [hXY, Matrix.smul_mul]
    have hΓH : Γᴴ = Γ := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Γ, Matrix.conjTranspose_apply]
    have hYstarH : (Y.map star)ᴴ = Yᵀ := by ext a b; simp [Matrix.conjTranspose_apply]
    have hmul : Xᴴ * X = Γ * (Yᵀ * Y.map star) * Γ := by
      rw [hX_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hΓH, hYstarH]
      calc (star c • (Γ * Yᵀ)) * (c • (Y.map star * Γ))
          = (star c * c) • (Γ * Yᵀ * (Y.map star * Γ)) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = Γ * (Yᵀ * Y.map star) * Γ := by rw [hcc, one_smul]; simp only [Matrix.mul_assoc]
    have hconj (M : Matrix (Fin 2) (Fin 2) ℂ) :
        (Γ * M * Γ) 0 0 = M 1 1 ∧ (Γ * M * Γ) 0 1 = M 1 0 ∧
        (Γ * M * Γ) 1 0 = M 0 1 ∧ (Γ * M * Γ) 1 1 = M 0 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [Γ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    obtain ⟨hc00, hc01, hc10, hc11⟩ := hconj (Yᵀ * Y.map star)
    rw [hmul]
    ext a b; fin_cases a <;> fin_cases b
    · change (Γ * (Yᵀ * Y.map star) * Γ) 0 0 = (Yᴴ * Y) 0 0
      rw [hc00]; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using
        (hcol_norm 1).trans (hcol_norm 0).symm
    · change (Γ * (Yᵀ * Y.map star) * Γ) 0 1 = (Yᴴ * Y) 0 1
      rw [hc01]; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    · change (Γ * (Yᵀ * Y.map star) * Γ) 1 0 = (Yᴴ * Y) 1 0
      rw [hc10]; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    · change (Γ * (Yᵀ * Y.map star) * Γ) 1 1 = (Yᴴ * Y) 1 1
      rw [hc11]; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using
        (hcol_norm 0).trans (hcol_norm 1).symm
  have hSV : ∀ k : ℕ, X.toEuclideanLin.singularValues k = Yᴴ.toEuclideanLin.singularValues k := by
    intro k
    rw [Matrix.singularValues_toEuclideanLin_conjTranspose]
    exact (sq_eq_sq₀ (X.toEuclideanLin.singularValues_nonneg k)
      (Y.toEuclideanLin.singularValues_nonneg k)).mp (by
        rw [← Matrix.singularValues_conjTranspose_mul_self X k, hGram,
          Matrix.singularValues_conjTranspose_mul_self Y k])
  refine ⟨hGram, hSV, ?_⟩
  let G : Matrix (Fin 2) (Fin 2) ℂ := Yᴴ * Y
  have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Y
  let π : Fin 2 ≃ Fin 2 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = π j then 1 else 0
  have hP_mem : P ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    simp only [star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply, P,
      Matrix.of_apply, apply_ite star, star_one, star_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single (π a)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : π a ≠ π b := fun h ↦ hab (π.injective h)
        simp [hab, hne]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ (π a)) h
  let V_bar : Matrix.unitaryGroup (Fin 2) ℂ := hG.eigenvectorUnitary * ⟨P, hP_mem⟩
  let σ : Fin 2 → ℝ := fun k ↦ Yᴴ.toEuclideanLin.singularValues k
  have hσ_nonneg : ∀ j, 0 ≤ σ j := fun j ↦ Yᴴ.toEuclideanLin.singularValues_nonneg j
  have hσ0_pos : 0 < σ 0 := by
    have hsum : σ 0 ^ 2 + σ 1 ^ 2 = 2 := by
      have h := Matrix.frobenius_norm_sq_eq_sum_sq_singularValues Y
      rw [hYnorm, Real.sq_sqrt (by norm_num), Fintype.card_fin, Fin.sum_univ_two] at h
      simpa only [σ, Fin.val_zero, Fin.val_one,
        Matrix.singularValues_toEuclideanLin_conjTranspose] using h.symm
    have hsq10 : σ 1 ^ 2 ≤ σ 0 ^ 2 :=
      pow_le_pow_left₀ (hσ_nonneg 1) (Yᴴ.toEuclideanLin.singularValues_antitone zero_le_one) 2
    have h1sq : 1 ≤ σ 0 ^ 2 := by linarith
    exact lt_of_lt_of_le zero_lt_one (by nlinarith only [hσ_nonneg 0, h1sq])
  have hdiag : (V_bar : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * G *
      (V_bar : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun j : Fin 2 ↦ ((σ j ^ 2 : ℝ) : ℂ)) := by
    have heig := hG.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at heig
    have hstep : (V_bar : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * G *
        (V_bar : Matrix (Fin 2) (Fin 2) ℂ) =
        Pᴴ * Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) * P := by
      have h0 : (V_bar : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * G * (V_bar : Matrix (Fin 2) (Fin 2) ℂ) =
          Pᴴ * ((star hG.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) * G *
            (hG.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)) * P := by
        rw [show (V_bar : Matrix (Fin 2) (Fin 2) ℂ) =
          (hG.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) * P from rfl,
          Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]; rfl
      rw [h0, heig]
    rw [hstep]
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply,
      apply_ite star, star_one, star_zero, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (π b)]
    · rw [Finset.sum_eq_single (π a)]
      · by_cases hab : a = b
        · subst hab
          have heig_eq : hG.eigenvalues (π a) = σ a ^ 2 := by
            have h1 : hG.eigenvalues (π a) = hG.eigenvalues₀ a :=
              congrArg hG.eigenvalues₀ (Equiv.symm_apply_apply π a)
            have h2 := (Matrix.posSemidef_conjTranspose_mul_self
              Y).singularValues_toEuclideanLin_eq_eigenvalues₀ a
            rw [h1, ← h2, Matrix.singularValues_conjTranspose_mul_self Y a]
            simp [σ, Matrix.singularValues_toEuclideanLin_conjTranspose]
          simp [heig_eq, Complex.ofReal_pow]
        · have hne : π a ≠ π b := fun h ↦ hab (π.injective h)
          simp [hab, hne]
      · intro k _ hka; simp [hka]
      · intro h; exact absurd (Finset.mem_univ (π a)) h
    · intro l _ hlb; simp [hlb]
    · intro h; exact absurd (Finset.mem_univ (π b)) h
  have hY_gram : (Y * (V_bar : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
      (Y * (V_bar : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.diagonal (fun j : Fin 2 ↦ ((σ j ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.conjTranspose_mul]; simpa only [G, Matrix.mul_assoc] using hdiag
  have hX_gram : (X * (V_bar : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
      (X * (V_bar : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.diagonal (fun j : Fin 2 ↦ ((σ j ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X, hGram]
    simpa only [G, Matrix.mul_assoc] using hdiag
  obtain ⟨U_X, hUX⟩ := exists_unitary_mul_rectDiagLeft_of_conjTranspose_mul_self
    (X * (V_bar : Matrix (Fin 2) (Fin 2) ℂ)) σ hσ_nonneg hσ0_pos hX_gram
  obtain ⟨V_Y, hVY⟩ := exists_unitary_mul_rectDiagLeft_of_conjTranspose_mul_self
    (Y * (V_bar : Matrix (Fin 2) (Fin 2) ℂ)) σ hσ_nonneg hσ0_pos hY_gram
  have hV_mul : (V_bar : Matrix (Fin 2) (Fin 2) ℂ) * (V_bar : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V_bar.2
  have hX_res : X = (U_X : Matrix ι ι ℂ) *
      rectDiagLeft (Fintype.equivFin ι) (fun k ↦ X.toEuclideanLin.singularValues k) *
      (V_bar : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    rw [show (fun k : Fin 2 ↦ X.toEuclideanLin.singularValues k) = σ from funext fun k ↦ hSV k,
      ← hUX, Matrix.mul_assoc, hV_mul, Matrix.mul_one]
  have hrect_H : (rectDiagLeft (Fintype.equivFin ι) σ)ᴴ =
      rectDiagRight (Fintype.equivFin ι) σ := by
    ext j i
    by_cases h : (j : ℕ) = (Fintype.equivFin ι i : ℕ) <;>
      simp [Matrix.conjTranspose_apply, h, eq_comm]
  have hYH_res : Yᴴ = (V_bar : Matrix (Fin 2) (Fin 2) ℂ) *
      rectDiagRight (Fintype.equivFin ι) (fun k ↦ Yᴴ.toEuclideanLin.singularValues k) *
      (V_Y : Matrix ι ι ℂ)ᴴ := by
    have hY_eq : Y = (V_Y : Matrix ι ι ℂ) * rectDiagLeft (Fintype.equivFin ι) σ *
        (V_bar : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      rw [← hVY, Matrix.mul_assoc, hV_mul, Matrix.mul_one]
    have hYH := congrArg Matrix.conjTranspose hY_eq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hrect_H, ← Matrix.mul_assoc] at hYH
    exact hYH
  exact ⟨Fintype.equivFin ι, U_X, V_Y, V_bar, hX_res, hYH_res⟩

/-- **Strict non-reciprocal advantage witness (`Fin 3`)**: explicit `3`-port witness where the
non-symmetric unitary matrix `Θ_NR` achieves the target equation `X_SS = Θ_NR * Y` and
simultaneously attains all four channel-strength upper bounds (`maxStrengthSS_D`,
`maxStrengthSS_U`, `maxStrengthNoSS_D`, `maxStrengthNoSS_U`), while no symmetric unitary
(reciprocal) matrix `Θ` can simultaneously maximize either pair. -/
theorem remark3_strict_advantage_witness :
    let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let h_RDI : Fin 3 → ℂ := ![-s, 0, s]
    let h_BI : Fin 3 → ℂ := ![1, 0, 0]
    let h_ITU : Fin 3 → ℂ := ![s, s, 0]
    let Θ_NR : Matrix (Fin 3) (Fin 3) ℂ := !![-s, -s, 0; 0, 0, 1; s, -s, 0]
    h_RDI ≠ 0 ∧ h_BI ≠ 0 ∧ h_ITU ≠ 0 ∧
      h_RDI ⬝ᵥ h_BI ≠ 0 ∧ h_BI ⬝ᵥ h_ITU ≠ 0 ∧
      Θ_NR ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ ¬ Θ_NR.IsSymm ∧
      targetMatrixSS h_RDI h_BI h_ITU = Θ_NR * incidentMatrix h_BI h_ITU ∧
      (strengthSS_D h_RDI h_BI Θ_NR = maxStrengthSS_D h_RDI h_BI ∧
        strengthSS_U h_BI h_ITU Θ_NR = maxStrengthSS_U h_BI h_ITU) ∧
      (strengthNoSS_D h_RDI h_BI Θ_NR = maxStrengthNoSS_D h_RDI h_BI ∧
        strengthNoSS_U h_BI h_ITU Θ_NR = maxStrengthNoSS_U h_BI h_ITU) ∧
      (∀ Θ ∈ Matrix.unitaryGroup (Fin 3) ℂ, Θ.IsSymm →
        ¬ (strengthSS_D h_RDI h_BI Θ = maxStrengthSS_D h_RDI h_BI ∧
          strengthSS_U h_BI h_ITU Θ = maxStrengthSS_U h_BI h_ITU)) ∧
      (∀ Θ ∈ Matrix.unitaryGroup (Fin 3) ℂ, Θ.IsSymm →
        ¬ (strengthNoSS_D h_RDI h_BI Θ = maxStrengthNoSS_D h_RDI h_BI ∧
          strengthNoSS_U h_BI h_ITU Θ = maxStrengthNoSS_U h_BI h_ITU)) := by
  intro s h_RDI h_BI h_ITU Θ_NR
  have hs_pos : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs_sq : s ^ 2 = (1 / 2 : ℂ) := by
    dsimp only [s]
    rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs_mul : s * s = (2⁻¹ : ℂ) := by rw [← sq, hs_sq]; norm_num
  have hs_half : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  have hs_neg_half : -(2⁻¹ : ℂ) + -(2⁻¹ : ℂ) = -1 := by norm_num
  have hs_norm_sq : ‖s‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [show ‖s‖ = (Real.sqrt 2)⁻¹ by simp [s, Complex.norm_real], inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hs_star : star s = s := Complex.conj_ofReal _
  have hs_conj : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
  have hRDI : h_RDI ≠ 0 := fun h ↦ hs_ne (by simpa [h_RDI] using congrFun h 2)
  have hBI : h_BI ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [h_BI] using congrFun h 0)
  have hITU : h_ITU ≠ 0 := fun h ↦ hs_ne (by simpa [h_ITU] using congrFun h 0)
  have hdotD : h_RDI ⬝ᵥ h_BI = -s := by simp [h_RDI, h_BI, dotProduct, Fin.sum_univ_three]
  have hdotU : h_BI ⬝ᵥ h_ITU = s := by simp [h_BI, h_ITU, dotProduct, Fin.sum_univ_three]
  have hdotD_ne : h_RDI ⬝ᵥ h_BI ≠ 0 := by rw [hdotD]; exact neg_ne_zero.mpr hs_ne
  have hdotU_ne : h_BI ⬝ᵥ h_ITU ≠ 0 := by rw [hdotU]; exact hs_ne
  have hn_RDI : ‖WithLp.toLp 2 h_RDI‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖h_RDI 0‖ ^ 2 + ‖h_RDI 1‖ ^ 2 + ‖h_RDI 2‖ ^ 2 = 1 ^ 2
    rw [show h_RDI 0 = -s from rfl, show h_RDI 1 = 0 from rfl, show h_RDI 2 = s from rfl,
      norm_neg, norm_zero, zero_pow two_ne_zero, add_zero, hs_norm_sq]
    norm_num
  have hn_BI : ‖WithLp.toLp 2 h_BI‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [h_BI]
  have hn_ITU : ‖WithLp.toLp 2 h_ITU‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖h_ITU 0‖ ^ 2 + ‖h_ITU 1‖ ^ 2 + ‖h_ITU 2‖ ^ 2 = 1 ^ 2
    rw [show h_ITU 0 = s from rfl, show h_ITU 1 = s from rfl, show h_ITU 2 = 0 from rfl,
      norm_zero, zero_pow two_ne_zero, add_zero, hs_norm_sq]
    norm_num
  have hnormVec {v : Fin 3 → ℂ} (hv : ‖WithLp.toLp 2 v‖ = 1) : normalizeVec v = v := by
    rw [normalizeVec_def, hv, Complex.ofReal_one, inv_one, one_smul]
  have hnormVec_RDI : normalizeVec h_RDI = h_RDI := hnormVec hn_RDI
  have hnormVec_BI : normalizeVec h_BI = h_BI := hnormVec hn_BI
  have hnormVec_ITU : normalizeVec h_ITU = h_ITU := hnormVec hn_ITU
  have halphaD : alphaD h_RDI h_BI = 1 := by
    rw [alphaD_def, hdotD, neg_neg]
    have hmul := norm_mul_phaseFactor s
    rw [show (‖s‖ : ℂ) = s by simp [s, Complex.norm_real]] at hmul
    exact mul_left_cancel₀ hs_ne (hmul.trans (mul_one s).symm)
  have halphaU : alphaU h_BI h_ITU = -1 := by
    rw [alphaU_def, hdotU]
    have hmul := norm_mul_phaseFactor (-s)
    rw [show (‖-s‖ : ℂ) = s by simp [s, norm_neg, Complex.norm_real]] at hmul
    exact mul_left_cancel₀ hs_ne (hmul.trans (mul_neg_one s).symm)
  have hΘ_mem : Θ_NR ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Θ_NR, star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, hs_conj, hs_mul, hs_half]
  have hΘ_not_symm : ¬ Θ_NR.IsSymm := fun hsymm ↦
    hs_ne (by simpa [Θ_NR] using (congrFun (congrFun hsymm.eq 0) 1).symm)
  have htarget : targetMatrixSS h_RDI h_BI h_ITU = Θ_NR * incidentMatrix h_BI h_ITU := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [targetMatrixSS_apply, incidentMatrix_apply, halphaD, halphaU, hnormVec_RDI,
        hnormVec_BI, hnormVec_ITU, hs_star, Θ_NR, h_RDI, h_BI, h_ITU, Matrix.mul_apply,
        Fin.sum_univ_three, hs_mul, hs_neg_half]
  have hSS_D : strengthSS_D h_RDI h_BI Θ_NR = maxStrengthSS_D h_RDI h_BI := by
    refine strengthSS_D_eq_maxStrengthSS_D_of_cond hRDI hBI ?_
    have hcol0 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℂ ↦ M.col 0) htarget
    rwa [targetMatrixSS_col_zero, mul_col_eq_mulVec_col, incidentMatrix_col_zero] at hcol0
  have hSS_U : strengthSS_U h_BI h_ITU Θ_NR = maxStrengthSS_U h_BI h_ITU := by
    refine strengthSS_U_eq_maxStrengthSS_U_of_cond hBI hITU ?_
    have hcol1 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℂ ↦ M.col 1) htarget
    rwa [targetMatrixSS_col_one, mul_col_eq_mulVec_col, incidentMatrix_col_one] at hcol1
  have hNoSS_D : strengthNoSS_D h_RDI h_BI Θ_NR = maxStrengthNoSS_D h_RDI h_BI := by
    refine strengthNoSS_D_eq_maxStrengthNoSS_D_of_cond hRDI hBI ?_
    ext i; fin_cases i <;>
      simp [hnormVec_RDI, hnormVec_BI, h_RDI, h_BI, Θ_NR, hs_star, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hNoSS_U : strengthNoSS_U h_BI h_ITU Θ_NR = maxStrengthNoSS_U h_BI h_ITU := by
    rw [strengthNoSS_U_eq_maxStrengthNoSS_U_iff hBI hITU hΘ_mem]
    refine ⟨-1, by simp, ?_⟩
    ext i; fin_cases i <;>
      simp [hnormVec_BI, hnormVec_ITU, h_BI, h_ITU, Θ_NR, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hs_mul, hs_neg_half]
  have hno_symm_SS : ∀ Θ ∈ Matrix.unitaryGroup (Fin 3) ℂ, Θ.IsSymm →
      ¬ (strengthSS_D h_RDI h_BI Θ = maxStrengthSS_D h_RDI h_BI ∧
        strengthSS_U h_BI h_ITU Θ = maxStrengthSS_U h_BI h_ITU) := by
    intro Θ hΘ hsymm ⟨hD, hU⟩
    have heq := (exists_symm_unitary_maxStrengthSS_iff hRDI hBI hITU hdotD_ne hdotU_ne).mp
      ⟨Θ, hΘ, hsymm, hD, hU⟩
    have h2 : s = 0 := by
      simpa [halphaD, halphaU, hnormVec_RDI, hnormVec_ITU, h_RDI, h_ITU] using congrFun heq 2
    exact hs_ne h2
  have hno_symm_NoSS : ∀ Θ ∈ Matrix.unitaryGroup (Fin 3) ℂ, Θ.IsSymm →
      ¬ (strengthNoSS_D h_RDI h_BI Θ = maxStrengthNoSS_D h_RDI h_BI ∧
        strengthNoSS_U h_BI h_ITU Θ = maxStrengthNoSS_U h_BI h_ITU) := by
    intro Θ hΘ hsymm ⟨hD, hU⟩
    obtain ⟨c, _, heq⟩ := (exists_symm_unitary_maxStrengthNoSS_iff hRDI hBI hITU).mp
      ⟨Θ, hΘ, hsymm, hD, hU⟩
    have h2 : s = 0 := by
      have h := congrFun heq 2
      rw [Pi.smul_apply, Pi.star_apply, Pi.star_apply, hnormVec_RDI, hnormVec_ITU,
        show h_RDI 2 = s from rfl, show h_ITU 2 = 0 from rfl, hs_star, star_zero, smul_zero] at h
      exact h
    exact hs_ne h2
  exact ⟨hRDI, hBI, hITU, hdotD_ne, hdotU_ne, hΘ_mem, hΘ_not_symm, htarget,
    ⟨hSS_D, hSS_U⟩, ⟨hNoSS_D, hNoSS_U⟩, hno_symm_SS, hno_symm_NoSS⟩

end Remark3

end Papers.arxiv_2411_04370
