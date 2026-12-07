module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Emelianenko, Guy B. Oldaker IV, "On the
   Optimality of CVOD-based Column Selection", arXiv:2403.00121v2,
   https://arxiv.org/abs/2403.00121v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2403_00121.Algorithms
public import Papers.arxiv_2403_00121.Preliminaries
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning
import Papers.arxiv_2403_00121.FrobeniusSVD
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# CSSP Reconstruction Error Bounds in Terms of CVOD Energy and SVD Truncation

Formalization of Section 4.2 (`Error Bounds`, Theorem 3, Theorem 4,
and the combined bound Theorem 5) of `arXiv:2403.00121v2`:

- `csspError`, `csspError_cvod`, `csspError_adaptCvod`, and `csspError_paper_counterexample`:
  bounds the column ID reconstruction error by `ζ * √(cvodEnergy A part d U)`, where
  `ζ = max_s (1 + ‖C_{σ(s)}⁺‖_2 ‖V_{σ(s)}‖_2)`, together with a concrete `2 × 2` counterexample
  refuting the missing square root on `\mathcal{G}^*` in Theorem 3.
- `energyError`, `energyError_cvod`, and `energyError_adaptCvod`: bounds `cvodEnergy` at centroid
  optimality by `‖A - A_r‖_F² + (1 - 1 / L*) ‖A_r‖_F²`, where `L* = sup_i ⌈r / d_i⌉`.
- `cvodCsspError`, `cvodCsspError_cvod`, and `cvodCsspError_adaptCvod`: combined ID error bound
  (`main.tex` lines 607–610) for `\mathsf{CVOD+CSSP}` and `\mathsf{adaptCVOD+CSSP}`.
- `intended_domain_joint_witness`: explicit non-degenerate rank-4 matrix (`m = n = 4, r = k = 2`)
  jointly inhabiting every hypothesis of `partitionedCSSP_rank_eq`, `csspError`, `energyError`, and
  `cvodCsspError`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2403_00121

/-! ### Column ID Error in Terms of CVOD Energy (Theorem 3) -/

section CsspEnergyBound

open scoped Matrix.Norms.Frobenius

/-- Local CSSP conditioning factor
`\zeta = \max_s (1 + ‖C_{σ(s)}⁺‖_2 ‖V_{σ(s)}‖_2)` characterizing the conditioning of columns
selected from each Voronoi block. -/
noncomputable def csspConditionNumber {m n k : ℕ} (hk_pos : 0 < k)
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p')) : ℝ :=
  let σ := sortClusterPerm U
  let C_i := fun s : Fin k ↦ partitionedCSSPLocalMatrix A part d σ cssp hd_card s.1 s.2
  let V_i := fun s : Fin k ↦ blockMatrix A part (σ s)
  Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
    (fun s : Fin k ↦ 1 + Matrix.spectralNorm (C_i s).pinv * Matrix.spectralNorm (V_i s))

/-- Definitional expansion of `csspConditionNumber`. -/
theorem csspConditionNumber_def {m n k : ℕ} (hk_pos : 0 < k)
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p')) :
    csspConditionNumber hk_pos A part d hd_card U cssp =
      let σ := sortClusterPerm U
      let C_i := fun s : Fin k ↦ partitionedCSSPLocalMatrix A part d σ cssp hd_card s.1 s.2
      let V_i := fun s : Fin k ↦ blockMatrix A part (σ s)
      Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
        (fun s : Fin k ↦ 1 + Matrix.spectralNorm (C_i s).pinv * Matrix.spectralNorm (V_i s)) := by
  rfl

/-- `csspConditionNumber` is always nonnegative. -/
theorem csspConditionNumber_nonneg {m n k : ℕ} (hk_pos : 0 < k)
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p')) :
    0 ≤ csspConditionNumber hk_pos A part d hd_card U cssp := by
  rw [csspConditionNumber_def]
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ ⟨0, hk_pos⟩))
  exact add_nonneg zero_le_one
    (mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))

/-- Repaired Theorem 3 (`main.tex` lines 531–558): for any column partition
`part : Fin n → Fin k` (`0 < k`) with top-`d_i` left singular bases `U_i` of `V_i` and valid
`\mathsf{PartitionedCSSP}` selection `C`,
`‖(1 - C * C.pinv) * A‖ ≤ ζ * √(cvodEnergy A part d U)`,
where `ζ = csspConditionNumber hk_pos A part d hd_card U cssp`. -/
theorem csspError {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hk_pos : 0 < k)
    (part : Fin n → Fin k)
    (d : Fin k → ℕ) (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (hU : ∀ i : Fin k, Matrix.IsTopLeftSingularBasis (blockMatrix A part i) (d i) (U i))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hcssp : IsValidCSSPSelector cssp)
    (hrank_cond : ∀ s : Fin k,
      d (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A part d (sortClusterPerm U) cssp
          hd_card s.1 s.2).rank) :
    let C := partitionedCSSP A part d hd_card U cssp
    let ζ := csspConditionNumber hk_pos A part d hd_card U cssp
    ‖(1 - C * C.pinv) * A‖ ≤ ζ * Real.sqrt (cvodEnergy A part d U) := by
  set σ := sortClusterPerm U
  intro C ζ
  set C_i := fun s : Fin k ↦ partitionedCSSPLocalMatrix A part d σ cssp hd_card s.1 s.2
  set V_i := fun s : Fin k ↦ blockMatrix A part (σ s)
  obtain ⟨_, hloc_rank⟩ :=
    partitionedCSSP_rank_eq A part d hd_card U cssp hcssp hrank_cond
  have hζ_nonneg : 0 ≤ ζ := csspConditionNumber_nonneg hk_pos A part d hd_card U cssp
  have hblock : ∀ s : Fin k,
      ‖(1 - C * C.pinv) * V_i s‖ ^ 2 ≤
        ζ ^ 2 * ‖(1 - U (σ s) * (U (σ s))ᵀ) * V_i s‖ ^ 2 := by
    intro s
    obtain ⟨f, hf⟩ := partitionedCSSPLocalMatrix_eq_submatrix A part d hd_card U cssp s
    have hsub : ‖(1 - C * C.pinv) * V_i s‖ ≤ ‖(1 - C_i s * (C_i s).pinv) * V_i s‖ := by
      have h1 := frobenius_norm_one_sub_mul_pinv_submatrix_le C f (V_i s)
      have hCsub : C.submatrix id f = C_i s := hf.symm
      rwa [hCsub] at h1
    have hdm : d (σ s) ≤ m :=
      (hloc_rank s) ▸ (by simpa using (C_i s).rank_le_card_height)
    have hcols : ∃ sel : Fin (d (σ s)) → BlockCols part (σ s),
        C_i s = (V_i s).submatrix id sel :=
      ⟨partitionedCSSPLocalIdx A part d σ cssp hd_card s.1 s.2,
        partitionedCSSPLocalMatrix_def A part d σ cssp hd_card s.1 s.2⟩
    have hloc := frobenius_norm_one_sub_mul_pinv_le_of_isTopLeftSingularBasis
      (V_i s) hdm (hU (σ s)) hcols (hloc_rank s)
    have hζ_le : 1 + Matrix.spectralNorm (C_i s).pinv * Matrix.spectralNorm (V_i s) ≤ ζ := by
      dsimp only [ζ]
      rw [csspConditionNumber_def]
      exact Finset.le_sup'
        (fun t : Fin k ↦ 1 + Matrix.spectralNorm (C_i t).pinv * Matrix.spectralNorm (V_i t))
        (Finset.mem_univ s)
    have hprod : ‖(1 - C * C.pinv) * V_i s‖ ≤
        ζ * ‖(1 - U (σ s) * (U (σ s))ᵀ) * V_i s‖ :=
      hsub.trans (hloc.trans (mul_le_mul_of_nonneg_right hζ_le (norm_nonneg _)))
    have hsq := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hζ_nonneg (norm_nonneg _))).mpr hprod
    simpa only [mul_pow] using hsq
  have hpart_eq : ‖(1 - C * C.pinv) * A‖ ^ 2 =
      ∑ s : Fin k, ‖(1 - C * C.pinv) * V_i s‖ ^ 2 := by
    rw [frobenius_norm_mul_sq_partition (1 - C * C.pinv) A part]
    symm
    exact Equiv.sum_comp σ (fun i ↦ ‖(1 - C * C.pinv) * blockMatrix A part i‖ ^ 2)
  have hG_eq : cvodEnergy A part d U =
      ∑ s : Fin k, ‖(1 - U (σ s) * (U (σ s))ᵀ) * V_i s‖ ^ 2 := by
    rw [cvodEnergy_eq_sum_frobenius_norm_sq]
    symm
    exact Equiv.sum_comp σ (fun i ↦ ‖(1 - U i * (U i)ᵀ) * blockMatrix A part i‖ ^ 2)
  have hsq : ‖(1 - C * C.pinv) * A‖ ^ 2 ≤
      (ζ * Real.sqrt (cvodEnergy A part d U)) ^ 2 := by
    calc ‖(1 - C * C.pinv) * A‖ ^ 2
        = ∑ s : Fin k, ‖(1 - C * C.pinv) * V_i s‖ ^ 2 := hpart_eq
      _ ≤ ∑ s : Fin k, ζ ^ 2 * ‖(1 - U (σ s) * (U (σ s))ᵀ) * V_i s‖ ^ 2 :=
            Finset.sum_le_sum fun s _ ↦ hblock s
      _ = ζ ^ 2 * ∑ s : Fin k, ‖(1 - U (σ s) * (U (σ s))ᵀ) * V_i s‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = ζ ^ 2 * cvodEnergy A part d U := by rw [hG_eq]
      _ = (ζ * Real.sqrt (cvodEnergy A part d U)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (cvodEnergy_nonneg A part d U)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Specialization of `csspError` to `\mathsf{CVOD+CSSP}` after `iter` iterations of `\mathsf{CVOD}`
and centroid update via `updateCentroidsFixed`. -/
theorem csspError_cvod {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hk_pos : 0 < k)
    (part₀ : Fin n → Fin k) {d : Fin k → ℕ} (hd : ∀ i, d i ≤ m) (iter : ℕ)
    (hd_card : ∀ i : Fin k,
      d i ≤ Fintype.card (BlockCols (cvodIter hk_pos A hd part₀ iter) i))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hcssp : IsValidCSSPSelector cssp)
    (hrank_cond : ∀ s : Fin k,
      let part := cvodIter hk_pos A hd part₀ iter
      let U := updateCentroidsFixed A part hd
      d (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A part d (sortClusterPerm U) cssp
          hd_card s.1 s.2).rank) :
    let part := cvodIter hk_pos A hd part₀ iter
    let U := updateCentroidsFixed A part hd
    let C := partitionedCSSP A part d hd_card U cssp
    let ζ := csspConditionNumber hk_pos A part d hd_card U cssp
    ‖(1 - C * C.pinv) * A‖ ≤ ζ * Real.sqrt (cvodEnergy A part d U) :=
  csspError A hk_pos (cvodIter hk_pos A hd part₀ iter) d hd_card
    (updateCentroidsFixed A (cvodIter hk_pos A hd part₀ iter) hd)
    (updateCentroidsFixed_isTopLeftSingularBasis A (cvodIter hk_pos A hd part₀ iter) hd)
    cssp hcssp hrank_cond

/-- Specialization of `csspError` to `\mathsf{adaptCVOD+CSSP}` after one `adaptCvodStep` and
centroid update via `updateCentroidsFixed`. -/
theorem csspError_adaptCvod {m n r k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hr_pos : 0 < r)
    (part₀ : Fin n → Fin k) (hr : r ≤ totalBlockSVSlots m part₀)
    (hd_card : ∀ s : Fin (adaptCvodStep A part₀ hr_pos hr).1,
      (adaptCvodStep A part₀ hr_pos hr).2.2 s ≤
        Fintype.card (BlockCols (adaptCvodStep A part₀ hr_pos hr).2.1 s))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hcssp : IsValidCSSPSelector cssp)
    (hrank_cond : ∀ s : Fin (adaptCvodStep A part₀ hr_pos hr).1,
      let step := adaptCvodStep A part₀ hr_pos hr
      let hd : ∀ i, step.2.2 i ≤ m := updateCentroidsAdapt_dim_le A part₀ hr
      let U := updateCentroidsFixed A step.2.1 hd
      step.2.2 (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A step.2.1 step.2.2
          (sortClusterPerm U) cssp hd_card s.1 s.2).rank) :
    let step := adaptCvodStep A part₀ hr_pos hr
    let hk_pos : 0 < step.1 := updateCentroidsAdapt_pos A part₀ hr_pos hr
    let hd : ∀ i, step.2.2 i ≤ m := updateCentroidsAdapt_dim_le A part₀ hr
    let U := updateCentroidsFixed A step.2.1 hd
    let C := partitionedCSSP A step.2.1 step.2.2 hd_card U cssp
    let ζ := csspConditionNumber hk_pos A step.2.1 step.2.2 hd_card U cssp
    ‖(1 - C * C.pinv) * A‖ ≤ ζ * Real.sqrt (cvodEnergy A step.2.1 step.2.2 U) := by
  intro step hk_pos hd U
  exact csspError A hk_pos step.2.1 step.2.2 hd_card U
    (updateCentroidsFixed_isTopLeftSingularBasis A step.2.1 hd) cssp hcssp hrank_cond

/-- Multi-step specialization of `csspError` to `\mathsf{adaptCVOD+CSSP}` after `iter + 1`
iterations of `adaptCVOD` and centroid update via `updateCentroidsFixed`. -/
theorem csspError_adaptCvodIter {m n r k₀ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hr_pos : 0 < r) (hrA : r ≤ A.rank)
    (part₀ : Fin n → Fin k₀) (iter : ℕ)
    (hd_card : ∀ s : Fin (adaptCvodResult A hr_pos hrA part₀ iter).1,
      (adaptCvodResult A hr_pos hrA part₀ iter).2.2 s ≤
        Fintype.card (BlockCols (adaptCvodResult A hr_pos hrA part₀ iter).2.1 s))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hcssp : IsValidCSSPSelector cssp)
    (hrank_cond : ∀ s : Fin (adaptCvodResult A hr_pos hrA part₀ iter).1,
      let res := adaptCvodResult A hr_pos hrA part₀ iter
      let hd : ∀ i, res.2.2 i ≤ m := adaptCvodResult_dim_le A hr_pos hrA part₀ iter
      let U := updateCentroidsFixed A res.2.1 hd
      res.2.2 (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A res.2.1 res.2.2
          (sortClusterPerm U) cssp hd_card s.1 s.2).rank) :
    let res := adaptCvodResult A hr_pos hrA part₀ iter
    let hk_pos : 0 < res.1 := adaptCvodResult_pos A hr_pos hrA part₀ iter
    let hd : ∀ i, res.2.2 i ≤ m := adaptCvodResult_dim_le A hr_pos hrA part₀ iter
    let U := updateCentroidsFixed A res.2.1 hd
    let C := partitionedCSSP A res.2.1 res.2.2 hd_card U cssp
    let ζ := csspConditionNumber hk_pos A res.2.1 res.2.2 hd_card U cssp
    ‖(1 - C * C.pinv) * A‖ ≤ ζ * Real.sqrt (cvodEnergy A res.2.1 res.2.2 U) := by
  intro res hk_pos hd U
  exact csspError A hk_pos res.2.1 res.2.2 hd_card U
    (updateCentroidsFixed_isTopLeftSingularBasis A res.2.1 hd) cssp hcssp hrank_cond

/-- Counterexample refuting the missing square root on `\mathcal{G}^*` in Theorem 3
(`main.tex` lines 531–536): for `A = diag(1 / 5, 1 / 10)` (`rank = 2`), `r = 1` (`d 0 = 1`),
`k = 1`, and `U₀ = [1, 0]ᵀ`, `\mathcal{G}^* = 1 / 100`, `ζ ∈ {2, 3}`, and
`ζ * \mathcal{G}^* ≤ 3 / 100 < 1 / 10 ≤ ‖(1 - C C⁺) A‖_F`. -/
theorem csspError_paper_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (part : Fin 2 → Fin 1) (d : Fin 1 → ℕ)
      (hd_card : ∀ i : Fin 1, d i ≤ Fintype.card (BlockCols part i))
      (U : (i : Fin 1) → Matrix (Fin 2) (Fin (d i)) ℝ),
      A.rank = 2 ∧
      d 0 = 1 ∧
      (∀ i : Fin 1, Matrix.IsTopLeftSingularBasis (blockMatrix A part i) (d i) (U i)) ∧
      let σ := sortClusterPerm U
      let C := partitionedCSSP A part d hd_card U greedyCSSP
      let C_i := fun s : Fin 1 ↦
        partitionedCSSPLocalMatrix A part d σ greedyCSSP hd_card s.1 s.2
      let V_i := fun s : Fin 1 ↦ blockMatrix A part (σ s)
      let ζ : ℝ := 1 + Matrix.spectralNorm (C_i 0).pinv * Matrix.spectralNorm (V_i 0)
      C.rank = 1 ∧
      ζ * cvodEnergy A part d U < ‖(1 - C * C.pinv) * A‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (![1 / 5, 1 / 10] : Fin 2 → ℝ) i else 0
  let part : Fin 2 → Fin 1 := fun _ ↦ 0
  let d : Fin 1 → ℕ := fun _ ↦ 1
  have hd_card : ∀ i : Fin 1, d i ≤ Fintype.card (BlockCols part i) := fun i ↦ by
    fin_cases i; decide
  let U : (i : Fin 1) → Matrix (Fin 2) (Fin (d i)) ℝ :=
    fun _ ↦ Matrix.of fun i _ ↦ (![1, 0] : Fin 2 → ℝ) i
  have hArank : A.rank = 2 := by
    have hdet : A.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      norm_num [A]
    simpa using Matrix.rank_of_det_ne_zero hdet
  let e : BlockCols part 0 ≃ Fin 2 :=
    { toFun := fun c ↦ c.1
      invFun := fun j ↦ ⟨j, rfl⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_e : ∀ f : Fin 2 → ℝ,
      (∑ c : BlockCols part 0, f c.1) = f 0 + f 1 := fun f ↦
    (Fintype.sum_equiv e (fun c : BlockCols part 0 ↦ f c.1) f (fun _ ↦ rfl)).trans
      (Fin.sum_univ_two f)
  have hV0_rank : (blockMatrix A part 0).rank = 2 := by
    have hdet : ((blockMatrix A part 0).submatrix id e.symm).det ≠ 0 := by
      have hsub : (blockMatrix A part 0).submatrix id e.symm = A := by
        ext i j; simp [blockMatrix_apply, e]
      rw [hsub, Matrix.det_fin_two]
      norm_num [A]
    have hge : 2 ≤ (blockMatrix A part 0).rank := by
      have hr2 : ((blockMatrix A part 0).submatrix id e.symm).rank = 2 := by
        simpa using Matrix.rank_of_det_ne_zero hdet
      have hsub_le := (blockMatrix A part 0).rank_submatrix_le id e.symm
      omega
    have hle : (blockMatrix A part 0).rank ≤ 2 := by
      simpa using (blockMatrix A part 0).rank_le_card_height
    exact le_antisymm hle hge
  have hU0_orth : (U 0).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Function.swap]
  have hV_spec : ∀ i : Fin 1, Matrix.spectralNorm (blockMatrix A part i) = 1 / 5 := by
    intro i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hle : Matrix.spectralNorm (blockMatrix A part 0) ≤ 1 / 5 := by
      refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      have h1 : (∑ c : BlockCols part 0, x.ofLp c ^ 2) =
          x.ofLp ⟨0, rfl⟩ ^ 2 + x.ofLp ⟨1, rfl⟩ ^ 2 := by
        rw [Fintype.sum_equiv e _ (fun j : Fin 2 ↦ x.ofLp (e.symm j) ^ 2) (fun _ ↦ by simp),
          Fin.sum_univ_two]
        rfl
      have h2 : (∑ r : Fin 2, ((blockMatrix A part 0).toEuclideanLin x).ofLp r ^ 2) =
          (1 / 5 * x.ofLp ⟨0, rfl⟩) ^ 2 + (1 / 10 * x.ofLp ⟨1, rfl⟩) ^ 2 := by
        rw [Fin.sum_univ_two]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          blockMatrix_apply]
        rw [hsum_e (fun j ↦ A 0 j * x.ofLp ⟨j, rfl⟩), hsum_e (fun j ↦ A 1 j * x.ofLp ⟨j, rfl⟩)]
        simp [A]
      rw [h1, h2]
      nlinarith [sq_nonneg (x.ofLp ⟨0, rfl⟩), sq_nonneg (x.ofLp ⟨1, rfl⟩)]
    have hge : 1 / 5 ≤ Matrix.spectralNorm (blockMatrix A part 0) := by
      have hv := Matrix.norm_toEuclideanLin_le_spectralNorm (blockMatrix A part 0)
        (EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ))
      have h1 : ‖(EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ) :
          EuclideanSpace ℝ (BlockCols part 0))‖ = 1 := by simp
      have h2 : ‖(blockMatrix A part 0).toEuclideanLin
          (EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ))‖ = 1 / 5 := by
        have hsq : ‖(blockMatrix A part 0).toEuclideanLin
            (EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ))‖ ^ 2 =
            (1 / 5 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp_rw [Real.norm_eq_abs, sq_abs]
          rw [Fin.sum_univ_two]
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            blockMatrix_apply]
          rw [hsum_e (fun j ↦ A 0 j *
              (EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ)).ofLp ⟨j, rfl⟩),
            hsum_e (fun j ↦ A 1 j *
              (EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ)).ofLp ⟨j, rfl⟩)]
          simp [A]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]
      simpa [h1, h2] using hv
    exact le_antisymm hle hge
  have hSV0 : (blockMatrix A part 0).singularValue 0 = 1 / 5 := by
    rw [Matrix.singularValue_zero_eq_spectralNorm, hV_spec 0]
  have hSV1 : (blockMatrix A part 0).singularValue 1 = 1 / 10 := by
    have hcard : Fintype.card (BlockCols part 0) = 2 := by simpa using Fintype.card_congr e
    have hnorm : ‖blockMatrix A part 0‖ ^ 2 = (1 / 5 : ℝ) ^ 2 + (1 / 10 : ℝ) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_col]
      simp only [blockMatrix_apply]
      rw [hsum_e (fun j ↦ ∑ r : Fin 2, A r j ^ 2), Fin.sum_univ_two, Fin.sum_univ_two]
      simp [A]
    have h0 := Matrix.frobenius_norm_sub_truncatedSVD_sq (blockMatrix A part 0) 0
    rw [Matrix.truncatedSVD_zero, sub_zero, Finset.sum_filter] at h0
    have hmin : min 2 (Fintype.card (BlockCols part 0)) = 2 := by rw [hcard]; simp
    have hsum_eq :
        (∑ j : Fin (min 2 (Fintype.card (BlockCols part 0))),
          if 0 ≤ (j : ℕ) then
            (Matrix.toEuclideanLin (blockMatrix A part 0)).singularValues j ^ 2
          else 0) =
        ∑ j : Fin 2,
          if 0 ≤ (j : ℕ) then (blockMatrix A part 0).singularValue j ^ 2 else 0 :=
      Fintype.sum_equiv (finCongr hmin) _
        (fun j : Fin 2 ↦
          if 0 ≤ (j : ℕ) then (blockMatrix A part 0).singularValue j ^ 2 else 0)
        fun j ↦ by simp [Matrix.singularValue_def]
    change ‖blockMatrix A part 0‖ ^ 2 =
      ∑ j : Fin (min 2 (Fintype.card (BlockCols part 0))),
        if 0 ≤ (j : ℕ) then
          (Matrix.toEuclideanLin (blockMatrix A part 0)).singularValues j ^ 2
        else 0 at h0
    rw [hsum_eq, Fin.sum_univ_two] at h0
    have hsum : ‖blockMatrix A part 0‖ ^ 2 =
        (blockMatrix A part 0).singularValue 0 ^ 2 +
          (blockMatrix A part 0).singularValue 1 ^ 2 := by
      simpa using h0
    rw [hnorm, hSV0] at hsum
    have hsq : (blockMatrix A part 0).singularValue 1 ^ 2 = (1 / 10 : ℝ) ^ 2 := by linarith
    rw [← Real.sqrt_sq ((blockMatrix A part 0).singularValue_nonneg 1), hsq,
      Real.sqrt_sq (by norm_num)]
  have hU : ∀ i : Fin 1, Matrix.IsTopLeftSingularBasis (blockMatrix A part i) (d i) (U i) := by
    intro i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hVVt : blockMatrix A part 0 * (blockMatrix A part 0)ᵀ =
        Matrix.of fun r c : Fin 2 ↦
          if r = c then (![(1 / 5 : ℝ) ^ 2, (1 / 10 : ℝ) ^ 2] : Fin 2 → ℝ) r else 0 := by
      ext r c
      rw [Matrix.mul_apply]
      simp only [blockMatrix_apply, Matrix.transpose_apply]
      rw [hsum_e (fun j ↦ A r j * A c j)]
      fin_cases r <;> fin_cases c <;> simp [A] <;> norm_num
    have hVtx_sq : ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖(blockMatrix A part 0)ᵀ.toEuclideanLin x‖ ^ 2 =
          ((1 / 5 : ℝ) * x.ofLp 0) ^ 2 + ((1 / 10 : ℝ) * x.ofLp 1) ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_equiv e _
        (fun j : Fin 2 ↦ ‖((blockMatrix A part 0)ᵀ.toEuclideanLin x).ofLp (e.symm j)‖ ^ 2)
        (fun _ ↦ by simp), Fin.sum_univ_two]
      simp_rw [Real.norm_eq_abs, sq_abs]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, blockMatrix_apply, e]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp [A]
    refine ⟨hU0_orth, ?_, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨(1 / 25 : ℝ) • y, ?_⟩
      rw [hVVt]
      ext r
      dsimp only [U, d]
      fin_cases r
      · simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, PiLp.smul_apply,
          smul_eq_mul, Fin.zero_eta, ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      · simp [Matrix.mulVec, dotProduct]
    · rintro _ ⟨y, rfl⟩
      change (if 1 = 0 then 0 else (blockMatrix A part 0).singularValue (1 - 1)) *
          ‖(U 0).toEuclideanLin y‖ ≤
        ‖(blockMatrix A part 0)ᵀ.toEuclideanLin ((U 0).toEuclideanLin y)‖
      simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hSV0]
      rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, hVtx_sq,
        EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      simp [U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring_nf
      exact le_rfl
    · intro z hz
      have hz0 : z.ofLp 0 = 0 := by
        have hmem : (U 0).toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ)) ∈
            LinearMap.range (U 0).toEuclideanLin := ⟨EuclideanSpace.single 0 1, rfl⟩
        have hinner := Submodule.inner_right_of_mem_orthogonal hmem hz
        simpa [U, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Function.swap] using hinner
      change ‖(blockMatrix A part 0)ᵀ.toEuclideanLin z‖ ≤
        (blockMatrix A part 0).singularValue 1 * ‖z‖
      rw [hSV1, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hVtx_sq,
        EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_two, hz0]
      ring_nf
      exact le_rfl
  refine ⟨A, part, d, hd_card, U, hArank, rfl, hU, ?_⟩
  intro σ C C_i V_i ζ
  let s₀ : Fin 1 := 0
  have hC0_rank : (C_i 0).rank = 1 := by
    let B := partitionedCSSPProjectedBlock A part d σ greedyCSSP hd_card s₀.1 s₀.2
    have hCprev : partitionedCSSPPrevMatrix A part d σ greedyCSSP
        hd_card s₀.1 (Nat.zero_le 1) = 0 := by
      ext r ⟨t, _⟩; exact Fin.elim0 t
    have hB_eq : B = blockMatrix A part (σ s₀) := by
      dsimp only [B]
      rw [partitionedCSSPProjectedBlock_def, hCprev, Matrix.zero_mul, sub_zero, Matrix.one_mul]
    let eσ : BlockCols part (σ s₀) ≃ Fin 2 :=
      { toFun := fun c ↦ c.1
        invFun := fun j ↦ ⟨j, Subsingleton.elim _ _⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hV_proj : B.rank = 2 := by
      rw [hB_eq]
      have hdetσ : ((blockMatrix A part (σ s₀)).submatrix id eσ.symm).det ≠ 0 := by
        have hsub : (blockMatrix A part (σ s₀)).submatrix id eσ.symm = A := by
          ext i j; simp [blockMatrix_apply, eσ]
        rw [hsub, Matrix.det_fin_two]
        norm_num [A]
      have hge : 2 ≤ (blockMatrix A part (σ s₀)).rank := by
        have hr2 : ((blockMatrix A part (σ s₀)).submatrix id eσ.symm).rank = 2 := by
          simpa using Matrix.rank_of_det_ne_zero hdetσ
        have hsub_le := (blockMatrix A part (σ s₀)).rank_submatrix_le id eσ.symm
        omega
      have hle : (blockMatrix A part (σ s₀)).rank ≤ 2 := by
        simpa using (blockMatrix A part (σ s₀)).rank_le_card_height
      exact le_antisymm hle hge
    have hle12 : d (σ s₀) ≤ B.rank := by
      rw [hV_proj]
      decide
    dsimp only [C_i]
    rw [partitionedCSSPLocalMatrix_def, partitionedCSSPLocalIdx_def, ← hB_eq]
    exact (isValidCSSPSelector_def _).mp greedyCSSP_isValid B (hd_card (σ s₀)) hle12
  let j₀ : Fin 2 := (partitionedCSSPLocalIdx A part d σ greedyCSSP hd_card s₀.1 s₀.2 0).1
  have hj₀_spec : C_i 0 = A.submatrix id (fun _ : Fin 1 ↦ j₀) := by
    ext r c
    fin_cases c
    dsimp only [C_i, j₀]
    rw [partitionedCSSPLocalMatrix_def]
    simp [blockMatrix_apply, s₀]
  have hj₀_cases : j₀ = 0 ∨ j₀ = 1 := by
    by_cases h0 : j₀ = 0
    · exact Or.inl h0
    · exact Or.inr (Fin.ext (by have hlt := j₀.isLt; have hne := Fin.val_ne_of_ne h0; omega))
  have hG_val : cvodEnergy A part d U = 1 / 100 := by
    rw [cvodEnergy_eq_sum_frobenius_norm_sq, Fin.sum_univ_one, frobenius_norm_sq_eq_sum_col,
      Fintype.sum_equiv e _
        (fun j : Fin 2 ↦
          ∑ r : Fin 2, (((1 : Matrix (Fin 2) (Fin 2) ℝ) - U 0 * (U 0)ᵀ) *
            blockMatrix A part 0) r (e.symm j) ^ 2)
        (fun _ ↦ by simp),
      Fin.sum_univ_two]
    dsimp only [A, U, d]
    simp [Matrix.mul_apply, Fin.sum_univ_two, e, Function.swap]; norm_num
  obtain ⟨f, hf⟩ := partitionedCSSPLocalMatrix_eq_submatrix A part d hd_card U greedyCSSP 0
  let g : (Σ s : Fin 1, Fin (d (σ s))) → Fin 1 := fun _ ↦ 0
  have hf0 : f 0 = ⟨0, 0⟩ := by
    rcases h : f 0 with ⟨t, c⟩
    obtain rfl : t = 0 := Subsingleton.elim t 0
    obtain rfl : c = 0 := Subsingleton.elim c 0
    rfl
  have hg : C = (C_i 0).submatrix id g := by
    ext r ⟨s, c⟩
    obtain rfl : s = 0 := Subsingleton.elim s 0
    obtain rfl : c = 0 := Subsingleton.elim c 0
    have h0 := congrFun (congrFun hf r) 0
    change C r ⟨0, 0⟩ = (C_i 0) r 0
    rw [← hf0]
    exact h0.symm
  have hC_rank : C.rank = 1 := by
    have h1 : C.rank ≤ (C_i 0).rank := by
      rw [hg]; exact (C_i 0).rank_submatrix_le id g
    have h2 : (C_i 0).rank ≤ C.rank := by
      dsimp only [C_i, C]
      rw [hf]
      exact Matrix.rank_submatrix_le _ id f
    omega
  have hC_eq_C0 : ‖(1 - C * C.pinv) * A‖ = ‖(1 - (C_i 0) * (C_i 0).pinv) * A‖ := by
    have hle1 : ‖(1 - C * C.pinv) * A‖ ≤ ‖(1 - (C_i 0) * (C_i 0).pinv) * A‖ := by
      have h := frobenius_norm_one_sub_mul_pinv_submatrix_le C f A
      rwa [← hf] at h
    have hle2 : ‖(1 - (C_i 0) * (C_i 0).pinv) * A‖ ≤ ‖(1 - C * C.pinv) * A‖ := by
      have h := frobenius_norm_one_sub_mul_pinv_submatrix_le (C_i 0) g A
      rwa [← hg] at h
    exact le_antisymm hle1 hle2
  refine ⟨hC_rank, ?_⟩
  have hV_norm : Matrix.spectralNorm (V_i 0) = 1 / 5 := hV_spec (σ 0)
  rcases hj₀_cases with hj0 | hj1
  · have hC0_val : C_i 0 = Matrix.of fun r (_ : Fin 1) ↦ (![1 / 5, 0] : Fin 2 → ℝ) r := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [hj₀_spec, hj0, A]
    have hC0_pinv : (C_i 0).pinv = Matrix.of fun (_ : Fin 1) c ↦ (![5, 0] : Fin 2 → ℝ) c := by
      refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [hC0_val, Matrix.mul_apply]
      · ext i j; fin_cases i; fin_cases j <;> simp [hC0_val, Matrix.mul_apply]
      · rw [Matrix.IsHermitian]; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hC0_val, Matrix.conjTranspose_apply, Matrix.mul_apply]
      · rw [Matrix.IsHermitian]; ext i j
        fin_cases i; fin_cases j
        simp [hC0_val, Matrix.conjTranspose_apply, Matrix.mul_apply]
    have hC0_spec : Matrix.spectralNorm (C_i 0).pinv = 5 := by
      have hle : Matrix.spectralNorm (C_i 0).pinv ≤ 5 := by
        refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp_rw [Real.norm_eq_abs, sq_abs]
        simp [hC0_pinv, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
        nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
      have hge : 5 ≤ Matrix.spectralNorm (C_i 0).pinv := by
        have hv := Matrix.norm_toEuclideanLin_le_spectralNorm (C_i 0).pinv
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        have h1 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
          by simp
        have h2 : ‖(C_i 0).pinv.toEuclideanLin (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ =
            5 := by
          have hsq : ‖(C_i 0).pinv.toEuclideanLin
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 = (5 : ℝ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp_rw [Real.norm_eq_abs, sq_abs]
            simp [hC0_pinv, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Function.swap]
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]
        simpa [h1, h2] using hv
      exact le_antisymm hle hge
    have hres : ‖(1 - C * C.pinv) * A‖ = 1 / 10 := by
      rw [hC_eq_C0, hC0_pinv, hC0_val]
      have hsq : ‖(1 - (Matrix.of fun r (_ : Fin 1) ↦ (![1 / 5, 0] : Fin 2 → ℝ) r) *
          (Matrix.of fun (_ : Fin 1) c ↦ (![5, 0] : Fin 2 → ℝ) c)) * A‖ ^ 2 =
          (1 / 10 : ℝ) ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_sq]
        dsimp only [A]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]
    have hζ : ζ = 2 := by
      simp only [ζ, hC0_spec, hV_norm]
      norm_num
    rw [hζ, hG_val, hres]
    norm_num
  · have hC0_val : C_i 0 = Matrix.of fun r (_ : Fin 1) ↦ (![0, 1 / 10] : Fin 2 → ℝ) r := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [hj₀_spec, hj1, A]
    have hC0_pinv : (C_i 0).pinv = Matrix.of fun (_ : Fin 1) c ↦ (![0, 10] : Fin 2 → ℝ) c := by
      refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [hC0_val, Matrix.mul_apply]
      · ext i j; fin_cases i; fin_cases j <;> simp [hC0_val, Matrix.mul_apply]
      · rw [Matrix.IsHermitian]; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hC0_val, Matrix.conjTranspose_apply, Matrix.mul_apply]
      · rw [Matrix.IsHermitian]; ext i j
        fin_cases i; fin_cases j
        simp [hC0_val, Matrix.conjTranspose_apply, Matrix.mul_apply]
    have hC0_spec : Matrix.spectralNorm (C_i 0).pinv = 10 := by
      have hle : Matrix.spectralNorm (C_i 0).pinv ≤ 10 := by
        refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp_rw [Real.norm_eq_abs, sq_abs]
        simp [hC0_pinv, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
        nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
      have hge : 10 ≤ Matrix.spectralNorm (C_i 0).pinv := by
        have hv := Matrix.norm_toEuclideanLin_le_spectralNorm (C_i 0).pinv
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        have h1 : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
          by simp
        have h2 : ‖(C_i 0).pinv.toEuclideanLin (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ =
            10 := by
          have hsq : ‖(C_i 0).pinv.toEuclideanLin
              (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ ^ 2 = (10 : ℝ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp_rw [Real.norm_eq_abs, sq_abs]
            simp [hC0_pinv, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Function.swap]
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]
        simpa [h1, h2] using hv
      exact le_antisymm hle hge
    have hres : ‖(1 - C * C.pinv) * A‖ = 1 / 5 := by
      rw [hC_eq_C0, hC0_pinv, hC0_val]
      have hsq : ‖(1 - (Matrix.of fun r (_ : Fin 1) ↦ (![0, 1 / 10] : Fin 2 → ℝ) r) *
          (Matrix.of fun (_ : Fin 1) c ↦ (![0, 10] : Fin 2 → ℝ) c)) * A‖ ^ 2 =
          (1 / 5 : ℝ) ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_sq]
        dsimp only [A]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]
    have hζ : ζ = 3 := by
      simp only [ζ, hC0_spec, hV_norm]
      norm_num
    rw [hζ, hG_val, hres]
    norm_num

end CsspEnergyBound

/-! ### CVOD Energy Bound in Terms of Truncated SVD (Theorem 4) -/

section EnergyTruncatedSVDBound

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_transpose_mul_le_of_isTopLeftSingularBasis {m d c : ℕ}
    {p : Type*} [Fintype p] [DecidableEq p]
    (V : Matrix (Fin m) p ℝ) (hdm : d ≤ m) (hcd : c ≤ d)
    {Uhat : Matrix (Fin m) (Fin d) ℝ} (hUhat : Matrix.IsTopLeftSingularBasis V d Uhat)
    {W : Matrix (Fin m) (Fin c) ℝ} (hW : W.IsOrthonormalCols) :
    ‖Wᵀ * V‖ ^ 2 ≤ ‖Uhatᵀ * V‖ ^ 2 := by
  classical
  have hW_rank : Wᵀ.rank ≤ d := by
    rw [Matrix.rank_transpose]
    exact (W.rank_le_card_width.trans_eq (Fintype.card_fin c)).trans hcd
  have hEY := Matrix.frobenius_norm_sub_truncatedSVD_sq_le_mul_nullSpaceProj Vᵀ hW_rank
  have hWpinv : Wᵀ.pinv = W := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.isOrthonormalCols_iff.mp hW, Matrix.one_mul]
    · rw [Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hW, Matrix.mul_one]
    · rw [Matrix.isOrthonormalCols_iff.mp hW]
      exact Matrix.isHermitian_one
    · rw [Matrix.IsHermitian]
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  have hnull : (Vᵀ * Wᵀ.nullSpaceProj)ᵀ = (1 - W * Wᵀ) * V := by
    rw [Matrix.nullSpaceProj_def, hWpinv, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
  rw [← Matrix.frobenius_norm_transpose (Vᵀ * _), hnull,
    frobenius_norm_transpose_sub_truncatedSVD_sq V d] at hEY
  have hpyW := frobenius_norm_sq_pythagoras_of_isOrthonormalCols hW V
  have hpyU := frobenius_norm_sq_pythagoras_of_isOrthonormalCols hUhat.1 V
  have hW_mul : ‖W * Wᵀ * V‖ = ‖Wᵀ * V‖ := by
    rw [Matrix.mul_assoc]
    exact hW.frobenius_norm_mul_left_eq (Wᵀ * V)
  have hU_mul : ‖Uhat * Uhatᵀ * V‖ = ‖Uhatᵀ * V‖ := by
    rw [Matrix.mul_assoc]
    exact hUhat.1.frobenius_norm_mul_left_eq (Uhatᵀ * V)
  have hU_res := frobenius_norm_one_sub_isTopLeftSingularBasis_sq V (by simpa using hdm) hUhat
  rw [hW_mul] at hpyW
  rw [hU_mul, hU_res] at hpyU
  linarith

private def sliceEquivFin {r d L : ℕ} (hd : 0 < d) (hL : r ≤ L * d) :
    (Σ l : Fin L, Fin (min d (r - l.1 * d))) ≃ Fin r where
  toFun p := ⟨p.1.1 * d + p.2.1, by
    have h1 : p.2.1 < min d (r - p.1.1 * d) := p.2.2
    omega⟩
  invFun j := ⟨⟨j.1 / d, by
    have hj : j.1 < L * d := lt_of_lt_of_le j.2 hL
    exact Nat.div_lt_of_lt_mul (mul_comm L d ▸ hj)⟩,
    ⟨j.1 % d, lt_min (Nat.mod_lt j.1 hd) (by
      have hdiv : j.1 / d * d + j.1 % d = j.1 := Nat.div_add_mod' j.1 d
      have hj : j.1 < r := j.2
      change j.1 % d < r - j.1 / d * d
      omega)⟩⟩
  left_inv p := by
    rcases p with ⟨⟨l, hl⟩, ⟨t, ht⟩⟩
    have htd : t < d := lt_of_lt_of_le ht (Nat.min_le_left _ _)
    have hdiv : (l * d + t) / d = l := by
      rw [mul_comm l d, Nat.mul_add_div hd l t, Nat.div_eq_of_lt htd, add_zero]
    have hmod : (l * d + t) % d = t := by
      rw [mul_comm l d, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt htd]
    refine Sigma.ext (Fin.ext hdiv) ?_
    exact (Fin.heq_ext_iff (by simp [hdiv])).mpr hmod
  right_inv j := by
    ext
    exact Nat.div_add_mod' j.1 d

/-- Theorem 4 (`main.tex` lines 568–597): for `A` with `A.rank = ρ` and
`0 < r < ρ`, when every cluster `i : Fin k` (`0 < k`) has positive centroid dimension
`0 < d_i ≤ m` and `U_i` is a top-`d_i` left singular basis of `V_i`,
`cvodEnergy A part d U ≤ ‖A - A_r‖_F² + (1 - 1 / L*) ‖A_r‖_F²`,
where `L* = sup_i ⌈r / d_i⌉`. -/
theorem energyError {m n ρ r k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr : r < ρ)
    (hk_pos : 0 < k) (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_pos : ∀ i : Fin k, 0 < d i) (hd_le : ∀ i : Fin k, d i ≤ m)
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (hU : ∀ i : Fin k, Matrix.IsTopLeftSingularBasis (blockMatrix A part i) (d i) (U i)) :
    let L_star : ℕ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun i : Fin k ↦ Nat.ceil ((r : ℝ) / (d i : ℝ)))
    cvodEnergy A part d U ≤
      ‖A - A.truncatedSVD r‖ ^ 2 + (1 - 1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2 := by
  intro L_star
  have hrm : r ≤ m := by
    have hAm : A.rank ≤ m := by simpa using A.rank_le_card_height
    omega
  obtain ⟨U_r, hU_r⟩ := Matrix.exists_isTopLeftSingularBasis A (by simpa using hrm)
  have hL_pos : 0 < L_star := by
    have h0_pos : 0 < Nat.ceil ((r : ℝ) / (d ⟨0, hk_pos⟩ : ℝ)) :=
      Nat.ceil_pos.mpr
        (div_pos (Nat.cast_pos (α := ℝ).mpr hr_pos)
          (Nat.cast_pos (α := ℝ).mpr (hd_pos ⟨0, hk_pos⟩)))
    exact lt_of_lt_of_le h0_pos
      (Finset.le_sup' (fun j : Fin k ↦ Nat.ceil ((r : ℝ) / (d j : ℝ)))
        (Finset.mem_univ ⟨0, hk_pos⟩))
  have hL_real_pos : (0 : ℝ) < (L_star : ℝ) := Nat.cast_pos.mpr hL_pos
  have hblock_capt : ∀ i : Fin k,
      ‖U_rᵀ * blockMatrix A part i‖ ^ 2 ≤ (L_star : ℝ) * ‖(U i)ᵀ * blockMatrix A part i‖ ^ 2 := by
    intro i
    let L_i : ℕ := Nat.ceil ((r : ℝ) / (d i : ℝ))
    have hL_i_le : L_i ≤ L_star :=
      Finset.le_sup' (fun j : Fin k ↦ Nat.ceil ((r : ℝ) / (d j : ℝ))) (Finset.mem_univ i)
    have hr_le_mul : r ≤ L_i * d i := by
      have h1 : (r : ℝ) / (d i : ℝ) ≤ (L_i : ℝ) := Nat.le_ceil _
      have h2 : (r : ℝ) ≤ (L_i : ℝ) * (d i : ℝ) :=
        (div_le_iff₀ (Nat.cast_pos (α := ℝ).mpr (hd_pos i))).mp h1
      exact_mod_cast h2
    let e := sliceEquivFin (hd_pos i) hr_le_mul
    have hinj : Function.Injective e := e.injective
    let W : (l : Fin L_i) → Matrix (Fin m) (Fin (min (d i) (r - l.1 * d i))) ℝ :=
      fun l ↦ U_r.submatrix id (fun t ↦ e ⟨l, t⟩)
    have hW_orth : ∀ l : Fin L_i, (W l).IsOrthonormalCols := by
      intro l
      rw [Matrix.isOrthonormalCols_iff]
      ext a b
      have hab : (U_rᵀ * U_r) (e ⟨l, a⟩) (e ⟨l, b⟩) =
          (1 : Matrix (Fin r) (Fin r) ℝ) (e ⟨l, a⟩) (e ⟨l, b⟩) := by
        rw [Matrix.isOrthonormalCols_iff.mp hU_r.1]
      have hinj_l : e ⟨l, a⟩ = e ⟨l, b⟩ ↔ a = b := by
        constructor
        · intro h
          have h' := hinj h
          exact Fin.ext (by simpa using congrArg (fun p ↦ p.2.1) h')
        · intro h; subst h; rfl
      simpa [W, Matrix.mul_apply, Matrix.one_apply, hinj_l] using hab
    have hslice_le : ∀ l : Fin L_i,
        ‖(W l)ᵀ * blockMatrix A part i‖ ^ 2 ≤ ‖(U i)ᵀ * blockMatrix A part i‖ ^ 2 :=
      fun l ↦ frobenius_norm_transpose_mul_le_of_isTopLeftSingularBasis
        (blockMatrix A part i) (hd_le i) (Nat.min_le_left _ _) (hU i) (hW_orth l)
    have hsum_slices : ∑ l : Fin L_i, ‖(W l)ᵀ * blockMatrix A part i‖ ^ 2 =
        ‖U_rᵀ * blockMatrix A part i‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      simp_rw [frobenius_norm_sq_eq_sum_sq]
      rw [← Fintype.sum_sigma']
      symm
      refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
      refine Finset.sum_congr rfl fun c _ ↦ congrArg (· ^ 2) ?_
      have hj_eq : e (e.symm j) = j := e.apply_symm_apply j
      simp [W, Matrix.mul_apply, hj_eq]
    calc ‖U_rᵀ * blockMatrix A part i‖ ^ 2
        = ∑ l : Fin L_i, ‖(W l)ᵀ * blockMatrix A part i‖ ^ 2 := hsum_slices.symm
      _ ≤ ∑ _l : Fin L_i, ‖(U i)ᵀ * blockMatrix A part i‖ ^ 2 :=
            Finset.sum_le_sum fun l _ ↦ hslice_le l
      _ = (L_i : ℝ) * ‖(U i)ᵀ * blockMatrix A part i‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (L_star : ℝ) * ‖(U i)ᵀ * blockMatrix A part i‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL_i_le) (sq_nonneg _)
  have hsum_Ur : ∑ i : Fin k, ‖U_rᵀ * blockMatrix A part i‖ ^ 2 = ‖A.truncatedSVD r‖ ^ 2 := by
    rw [← frobenius_norm_mul_sq_partition U_rᵀ A part]
    exact frobenius_norm_mul_isTopLeftSingularBasis_sq A (by simpa using hrm) hU_r
  have hsum_Ui : (1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2 ≤
      ∑ i : Fin k, ‖(U i)ᵀ * blockMatrix A part i‖ ^ 2 := by
    calc (1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2
        = (1 / (L_star : ℝ)) * ∑ i : Fin k, ‖U_rᵀ * blockMatrix A part i‖ ^ 2 := by rw [hsum_Ur]
      _ ≤ (1 / (L_star : ℝ)) * ∑ i : Fin k, (L_star : ℝ) * ‖(U i)ᵀ * blockMatrix A part i‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hblock_capt i)
              (by positivity)
      _ = ∑ i : Fin k, ‖(U i)ᵀ * blockMatrix A part i‖ ^ 2 := by
            rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hL_real_pos.ne', one_mul]
  have hpy_blocks : cvodEnergy A part d U =
      ‖A‖ ^ 2 - ∑ i : Fin k, ‖(U i)ᵀ * blockMatrix A part i‖ ^ 2 := by
    rw [cvodEnergy_eq_sum_frobenius_norm_sq, frobenius_norm_sq_partition A part]
    have hsub : ∀ i : Fin k,
        ‖(1 - U i * (U i)ᵀ) * blockMatrix A part i‖ ^ 2 =
          ‖blockMatrix A part i‖ ^ 2 - ‖(U i)ᵀ * blockMatrix A part i‖ ^ 2 := by
      intro i
      have hpy := frobenius_norm_sq_pythagoras_of_isOrthonormalCols (hU i).1 (blockMatrix A part i)
      have hmul : ‖U i * (U i)ᵀ * blockMatrix A part i‖ =
          ‖(U i)ᵀ * blockMatrix A part i‖ := by
        rw [Matrix.mul_assoc]
        exact (hU i).1.frobenius_norm_mul_left_eq ((U i)ᵀ * blockMatrix A part i)
      rw [hmul] at hpy
      linarith
    simp_rw [hsub, Finset.sum_sub_distrib]
  have hpy_A := frobenius_norm_sub_truncatedSVD_sq_add_truncatedSVD_sq A r
  linarith

/-- Specialization of `energyError` to `\mathsf{CVOD}` after `iter` iterations. -/
theorem energyError_cvod {m n ρ r k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr : r < ρ)
    (hk_pos : 0 < k) (part₀ : Fin n → Fin k) {d : Fin k → ℕ}
    (hd_pos : ∀ i : Fin k, 0 < d i) (hd_le : ∀ i : Fin k, d i ≤ m) (iter : ℕ) :
    let part := cvodIter hk_pos A hd_le part₀ iter
    let U := updateCentroidsFixed A part hd_le
    let L_star : ℕ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun i : Fin k ↦ Nat.ceil ((r : ℝ) / (d i : ℝ)))
    cvodEnergy A part d U ≤
      ‖A - A.truncatedSVD r‖ ^ 2 + (1 - 1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2 :=
  energyError A hArank hr_pos hr hk_pos (cvodIter hk_pos A hd_le part₀ iter) d hd_pos hd_le
    (updateCentroidsFixed A (cvodIter hk_pos A hd_le part₀ iter) hd_le)
    (updateCentroidsFixed_isTopLeftSingularBasis A (cvodIter hk_pos A hd_le part₀ iter) hd_le)

/-- Specialization of `energyError` to `\mathsf{adaptCVOD}` on the surviving active clusters
returned by `updateCentroidsAdapt` (where every active centroid dimension is strictly positive). -/
theorem energyError_adaptCvod {m n ρ r k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr_lt : r < ρ)
    (part₀ : Fin n → Fin k) (hr : r ≤ totalBlockSVSlots m part₀) :
    let res := updateCentroidsAdapt A part₀ hr
    let k_tilde := res.1
    let d_tilde := res.2.2.1
    let U := res.2.2.2
    let hk_pos : 0 < k_tilde := updateCentroidsAdapt_pos A part₀ hr_pos hr
    let part_active : Fin n → Fin k_tilde := findVoronoiSets hk_pos A U
    let hd_le : ∀ s : Fin k_tilde, d_tilde s ≤ m := updateCentroidsAdapt_dim_le A part₀ hr
    let U_reopt := updateCentroidsFixed A part_active hd_le
    let L_star : ℕ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun s : Fin k_tilde ↦ Nat.ceil ((r : ℝ) / (d_tilde s : ℝ)))
    cvodEnergy A part_active d_tilde U_reopt ≤
      ‖A - A.truncatedSVD r‖ ^ 2 + (1 - 1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2 := by
  intro res k_tilde d_tilde U hk_pos part_active hd_le U_reopt L_star
  exact energyError A hArank hr_pos hr_lt hk_pos part_active d_tilde
    (updateCentroidsAdapt_dim_pos A part₀ hr) hd_le U_reopt
    (updateCentroidsFixed_isTopLeftSingularBasis A part_active hd_le)

/-- Multi-step specialization of `energyError` to `\mathsf{adaptCVOD}` after `iter + 1`
iterations. -/
theorem energyError_adaptCvodIter {m n ρ r k₀ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr_lt : r < ρ)
    (part₀ : Fin n → Fin k₀) (iter : ℕ) :
    let res := adaptCvodResult A hr_pos (hArank ▸ hr_lt.le) part₀ iter
    let hk_pos : 0 < res.1 := adaptCvodResult_pos A hr_pos (hArank ▸ hr_lt.le) part₀ iter
    let hd_le : ∀ s : Fin res.1, res.2.2 s ≤ m :=
      adaptCvodResult_dim_le A hr_pos (hArank ▸ hr_lt.le) part₀ iter
    let U_reopt := updateCentroidsFixed A res.2.1 hd_le
    let L_star : ℕ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun s : Fin res.1 ↦ Nat.ceil ((r : ℝ) / (res.2.2 s : ℝ)))
    cvodEnergy A res.2.1 res.2.2 U_reopt ≤
      ‖A - A.truncatedSVD r‖ ^ 2 + (1 - 1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2 := by
  intro res hk_pos hd_le U_reopt L_star
  exact energyError A hArank hr_pos hr_lt hk_pos res.2.1 res.2.2
    (adaptCvodResult_dim_pos A hr_pos (hArank ▸ hr_lt.le) part₀ iter) hd_le U_reopt
    (updateCentroidsFixed_isTopLeftSingularBasis A res.2.1 hd_le)

end EnergyTruncatedSVDBound

/-! ### Combined Partitioned CSSP Error Bound -/

section CombinedErrorBound

open scoped Matrix.Norms.Frobenius

/-- Combined partitioned CSSP reconstruction error bound (`main.tex` lines 607–610): for `A`
with `A.rank = ρ`, `0 < r < ρ`, `0 < k`, positive centroid dimensions `0 < d_i ≤ m`, top-`d_i`
left singular bases `U_i`, and valid `\mathsf{PartitionedCSSP}` selection `C`,
`‖(1 - C * C.pinv) * A‖ ≤ ζ * √(‖A - A_r‖_F² + (1 - 1 / L*) ‖A_r‖_F²)`. -/
theorem cvodCsspError {m n ρ r k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr : r < ρ)
    (hk_pos : 0 < k)
    (part : Fin n → Fin k)
    (d : Fin k → ℕ) (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (hd_pos : ∀ i : Fin k, 0 < d i) (hd_le : ∀ i : Fin k, d i ≤ m)
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (hU : ∀ i : Fin k, Matrix.IsTopLeftSingularBasis (blockMatrix A part i) (d i) (U i))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hcssp : IsValidCSSPSelector cssp)
    (hrank_cond : ∀ s : Fin k,
      d (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A part d (sortClusterPerm U) cssp
          hd_card s.1 s.2).rank) :
    let C := partitionedCSSP A part d hd_card U cssp
    let ζ := csspConditionNumber hk_pos A part d hd_card U cssp
    let L_star : ℕ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun i : Fin k ↦ Nat.ceil ((r : ℝ) / (d i : ℝ)))
    ‖(1 - C * C.pinv) * A‖ ≤
      ζ * Real.sqrt
        (‖A - A.truncatedSVD r‖ ^ 2 + (1 - 1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2) := by
  intro C ζ L_star
  have h1 := csspError A hk_pos part d hd_card U hU cssp hcssp hrank_cond
  have h2 := energyError A hArank hr_pos hr hk_pos part d hd_pos hd_le U hU
  have hζ_nonneg : 0 ≤ ζ := csspConditionNumber_nonneg hk_pos A part d hd_card U cssp
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) hζ_nonneg)

/-- Specialization of `cvodCsspError` to `\mathsf{CVOD+CSSP}`. -/
theorem cvodCsspError_cvod {m n ρ r k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr : r < ρ)
    (hk_pos : 0 < k)
    (part₀ : Fin n → Fin k) {d : Fin k → ℕ}
    (hd_pos : ∀ i : Fin k, 0 < d i) (hd_le : ∀ i : Fin k, d i ≤ m) (iter : ℕ)
    (hd_card : ∀ i : Fin k,
      d i ≤ Fintype.card (BlockCols (cvodIter hk_pos A hd_le part₀ iter) i))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hcssp : IsValidCSSPSelector cssp)
    (hrank_cond : ∀ s : Fin k,
      let part := cvodIter hk_pos A hd_le part₀ iter
      let U := updateCentroidsFixed A part hd_le
      d (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A part d (sortClusterPerm U) cssp
          hd_card s.1 s.2).rank) :
    let part := cvodIter hk_pos A hd_le part₀ iter
    let U := updateCentroidsFixed A part hd_le
    let C := partitionedCSSP A part d hd_card U cssp
    let ζ := csspConditionNumber hk_pos A part d hd_card U cssp
    let L_star : ℕ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun i : Fin k ↦ Nat.ceil ((r : ℝ) / (d i : ℝ)))
    ‖(1 - C * C.pinv) * A‖ ≤
      ζ * Real.sqrt
        (‖A - A.truncatedSVD r‖ ^ 2 + (1 - 1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2) :=
  cvodCsspError A hArank hr_pos hr hk_pos (cvodIter hk_pos A hd_le part₀ iter) d hd_card
    hd_pos hd_le (updateCentroidsFixed A (cvodIter hk_pos A hd_le part₀ iter) hd_le)
    (updateCentroidsFixed_isTopLeftSingularBasis A (cvodIter hk_pos A hd_le part₀ iter) hd_le)
    cssp hcssp hrank_cond

/-- Specialization of `cvodCsspError` to `\mathsf{adaptCVOD+CSSP}`. -/
theorem cvodCsspError_adaptCvod {m n ρ r k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr_lt : r < ρ)
    (part₀ : Fin n → Fin k) (hr : r ≤ totalBlockSVSlots m part₀)
    (hd_card : ∀ s : Fin (adaptCvodStep A part₀ hr_pos hr).1,
      (adaptCvodStep A part₀ hr_pos hr).2.2 s ≤
        Fintype.card (BlockCols (adaptCvodStep A part₀ hr_pos hr).2.1 s))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hcssp : IsValidCSSPSelector cssp)
    (hrank_cond : ∀ s : Fin (adaptCvodStep A part₀ hr_pos hr).1,
      let step := adaptCvodStep A part₀ hr_pos hr
      let hd : ∀ i, step.2.2 i ≤ m := updateCentroidsAdapt_dim_le A part₀ hr
      let U := updateCentroidsFixed A step.2.1 hd
      step.2.2 (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A step.2.1 step.2.2
          (sortClusterPerm U) cssp hd_card s.1 s.2).rank) :
    let step := adaptCvodStep A part₀ hr_pos hr
    let hk_pos : 0 < step.1 := updateCentroidsAdapt_pos A part₀ hr_pos hr
    let hd : ∀ i, step.2.2 i ≤ m := updateCentroidsAdapt_dim_le A part₀ hr
    let U := updateCentroidsFixed A step.2.1 hd
    let C := partitionedCSSP A step.2.1 step.2.2 hd_card U cssp
    let ζ := csspConditionNumber hk_pos A step.2.1 step.2.2 hd_card U cssp
    let L_star : ℕ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun s : Fin step.1 ↦ Nat.ceil ((r : ℝ) / (step.2.2 s : ℝ)))
    ‖(1 - C * C.pinv) * A‖ ≤
      ζ * Real.sqrt
        (‖A - A.truncatedSVD r‖ ^ 2 + (1 - 1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2) := by
  intro step hk_pos hd U
  exact cvodCsspError A hArank hr_pos hr_lt hk_pos step.2.1 step.2.2 hd_card
    (updateCentroidsAdapt_dim_pos A part₀ hr) hd U
    (updateCentroidsFixed_isTopLeftSingularBasis A step.2.1 hd) cssp hcssp hrank_cond

/-- Multi-step specialization of `cvodCsspError` to `\mathsf{adaptCVOD+CSSP}` after `iter + 1`
iterations. -/
theorem cvodCsspError_adaptCvodIter {m n ρ r k₀ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr_lt : r < ρ)
    (part₀ : Fin n → Fin k₀) (iter : ℕ)
    (hd_card : ∀ s : Fin (adaptCvodResult A hr_pos (hArank ▸ hr_lt.le) part₀ iter).1,
      (adaptCvodResult A hr_pos (hArank ▸ hr_lt.le) part₀ iter).2.2 s ≤
        Fintype.card
          (BlockCols (adaptCvodResult A hr_pos (hArank ▸ hr_lt.le) part₀ iter).2.1 s))
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hcssp : IsValidCSSPSelector cssp)
    (hrank_cond : ∀ s : Fin (adaptCvodResult A hr_pos (hArank ▸ hr_lt.le) part₀ iter).1,
      let res := adaptCvodResult A hr_pos (hArank ▸ hr_lt.le) part₀ iter
      let hd : ∀ i, res.2.2 i ≤ m :=
        adaptCvodResult_dim_le A hr_pos (hArank ▸ hr_lt.le) part₀ iter
      let U := updateCentroidsFixed A res.2.1 hd
      res.2.2 (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A res.2.1 res.2.2
          (sortClusterPerm U) cssp hd_card s.1 s.2).rank) :
    let res := adaptCvodResult A hr_pos (hArank ▸ hr_lt.le) part₀ iter
    let hk_pos : 0 < res.1 := adaptCvodResult_pos A hr_pos (hArank ▸ hr_lt.le) part₀ iter
    let hd : ∀ i, res.2.2 i ≤ m :=
      adaptCvodResult_dim_le A hr_pos (hArank ▸ hr_lt.le) part₀ iter
    let U := updateCentroidsFixed A res.2.1 hd
    let C := partitionedCSSP A res.2.1 res.2.2 hd_card U cssp
    let ζ := csspConditionNumber hk_pos A res.2.1 res.2.2 hd_card U cssp
    let L_star : ℕ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun s : Fin res.1 ↦ Nat.ceil ((r : ℝ) / (res.2.2 s : ℝ)))
    ‖(1 - C * C.pinv) * A‖ ≤
      ζ * Real.sqrt
        (‖A - A.truncatedSVD r‖ ^ 2 + (1 - 1 / (L_star : ℝ)) * ‖A.truncatedSVD r‖ ^ 2) := by
  intro res hk_pos hd U
  exact cvodCsspError A hArank hr_pos hr_lt hk_pos res.2.1 res.2.2 hd_card
    (adaptCvodResult_dim_pos A hr_pos (hArank ▸ hr_lt.le) part₀ iter) hd U
    (updateCentroidsFixed_isTopLeftSingularBasis A res.2.1 hd) cssp hcssp hrank_cond

/-- Non-degenerate intended-domain joint witness (`m = n = 4, ρ = 4, r = 2, k = 2`,
`A = diag(4, 3, 2, 1)`) verifying that all hypotheses of `partitionedCSSP_rank_eq`, `csspError`,
`energyError`, and `cvodCsspError` are jointly inhabited and yield a full-rank `4 × 2` selection
`C` satisfying the combined error bound. -/
theorem intended_domain_joint_witness :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (part : Fin 4 → Fin 2) (d : Fin 2 → ℕ)
      (hd_card : ∀ i : Fin 2, d i ≤ Fintype.card (BlockCols part i))
      (U : (i : Fin 2) → Matrix (Fin 4) (Fin (d i)) ℝ),
      A.rank = 4 ∧
      (∀ i : Fin 2, 0 < d i ∧ d i ≤ 4) ∧
      (∀ i : Fin 2, Matrix.IsTopLeftSingularBasis (blockMatrix A part i) (d i) (U i)) ∧
      (∀ s : Fin 2,
        d (sortClusterPerm U s) ≤
          (partitionedCSSPProjectedBlock A part d (sortClusterPerm U) greedyCSSP
            hd_card s.1 s.2).rank) ∧
      (partitionedCSSP A part d hd_card U greedyCSSP).rank = 2 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![4, 3, 2, 1]
  let part : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let d : Fin 2 → ℕ := fun _ ↦ 1
  have hd_card : ∀ i : Fin 2, d i ≤ Fintype.card (BlockCols part i) := fun i ↦ by
    fin_cases i <;> decide
  let U₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun r _ ↦ (![1, 0, 0, 0] : Fin 4 → ℝ) r
  let U₁ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun r _ ↦ (![0, 0, 1, 0] : Fin 4 → ℝ) r
  let U : (i : Fin 2) → Matrix (Fin 4) (Fin (d i)) ℝ := fun i ↦ if i = 0 then U₀ else U₁
  have hArank : A.rank = 4 := by
    have hdet : A.det ≠ 0 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_four]
      norm_num
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hd_prop : ∀ i : Fin 2, 0 < d i ∧ d i ≤ 4 := fun i ↦ by fin_cases i <;> decide
  have hU0_orth : U₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b; simp [U₀, Matrix.mul_apply, Fin.sum_univ_four, Function.swap]
  have hU1_orth : U₁.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b; simp [U₁, Matrix.mul_apply, Fin.sum_univ_four, Function.swap]
  let e₀ : BlockCols part 0 ≃ Fin 2 :=
    { toFun := fun ⟨⟨c, hc4⟩, hc⟩ ↦ ⟨c, by
        rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
        · decide
        · decide
        · simp [part] at hc
        · simp [part] at hc⟩
      invFun := fun j ↦ ⟨⟨j.1, by omega⟩, by fin_cases j <;> rfl⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  let e₁ : BlockCols part 1 ≃ Fin 2 :=
    { toFun := fun ⟨⟨c, hc4⟩, hc⟩ ↦ ⟨c - 2, by
        rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
        · simp [part] at hc
        · simp [part] at hc
        · decide
        · decide⟩
      invFun := fun j ↦ ⟨⟨j.1 + 2, by omega⟩, by fin_cases j <;> rfl⟩
      left_inv := fun ⟨⟨c, hc4⟩, hc⟩ ↦ by
        ext
        change (c - 2) + 2 = c
        rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
        · simp [part] at hc
        · simp [part] at hc
        · rfl
        · rfl
      right_inv := fun _ ↦ by ext; simp }
  have hsum_e₀ : ∀ f : BlockCols part 0 → ℝ,
      (∑ c : BlockCols part 0, f c) = f ⟨0, rfl⟩ + f ⟨1, rfl⟩ := by
    intro f
    rw [Fintype.sum_equiv e₀ f (fun j : Fin 2 ↦ f (e₀.symm j)) (fun _ ↦ by simp),
      Fin.sum_univ_two]
    rfl
  have hsum_e₁ : ∀ f : BlockCols part 1 → ℝ,
      (∑ c : BlockCols part 1, f c) = f ⟨2, rfl⟩ + f ⟨3, rfl⟩ := by
    intro f
    rw [Fintype.sum_equiv e₁ f (fun j : Fin 2 ↦ f (e₁.symm j)) (fun _ ↦ by simp),
      Fin.sum_univ_two]
    rfl
  have hne01 : (⟨1, rfl⟩ : BlockCols part 0) ≠ ⟨0, rfl⟩ := by decide
  have hne23 : (⟨3, rfl⟩ : BlockCols part 1) ≠ ⟨2, rfl⟩ := by decide
  have hV0_spec : Matrix.spectralNorm (blockMatrix A part 0) = 4 := by
    have hle : Matrix.spectralNorm (blockMatrix A part 0) ≤ 4 := by
      refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      have h1 : (∑ c : BlockCols part 0, x.ofLp c ^ 2) =
          x.ofLp ⟨0, rfl⟩ ^ 2 + x.ofLp ⟨1, rfl⟩ ^ 2 :=
        hsum_e₀ (fun c ↦ x.ofLp c ^ 2)
      have h2 : (∑ r : Fin 4, ((blockMatrix A part 0).toEuclideanLin x).ofLp r ^ 2) =
          (4 * x.ofLp ⟨0, rfl⟩) ^ 2 + (3 * x.ofLp ⟨1, rfl⟩) ^ 2 := by
        rw [Fin.sum_univ_four]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          blockMatrix_apply]
        rw [hsum_e₀ (fun c ↦ A 0 c.1 * x.ofLp c),
          hsum_e₀ (fun c ↦ A 1 c.1 * x.ofLp c),
          hsum_e₀ (fun c ↦ A 2 c.1 * x.ofLp c),
          hsum_e₀ (fun c ↦ A 3 c.1 * x.ofLp c)]
        simp [A]
      rw [h1, h2]
      nlinarith [sq_nonneg (x.ofLp ⟨0, rfl⟩), sq_nonneg (x.ofLp ⟨1, rfl⟩)]
    have hge : 4 ≤ Matrix.spectralNorm (blockMatrix A part 0) := by
      have hv := Matrix.norm_toEuclideanLin_le_spectralNorm (blockMatrix A part 0)
        (EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ))
      have h1 : ‖(EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ) :
          EuclideanSpace ℝ (BlockCols part 0))‖ = 1 := by simp
      have h2 : ‖(blockMatrix A part 0).toEuclideanLin
          (EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ))‖ = 4 := by
        have hsq : ‖(blockMatrix A part 0).toEuclideanLin
            (EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ))‖ ^ 2 =
            (4 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp_rw [Real.norm_eq_abs, sq_abs]
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            blockMatrix_apply]
          rw [hsum_e₀ (fun c ↦ A 0 c.1 *
              (EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ)).ofLp c),
            hsum_e₀ (fun c ↦ A 1 c.1 *
              (EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ)).ofLp c),
            hsum_e₀ (fun c ↦ A 2 c.1 *
              (EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ)).ofLp c),
            hsum_e₀ (fun c ↦ A 3 c.1 *
              (EuclideanSpace.single (⟨0, rfl⟩ : BlockCols part 0) (1 : ℝ)).ofLp c)]
          simp [A, hne01]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]
      simpa [h1, h2] using hv
    exact le_antisymm hle hge
  have hV1_spec : Matrix.spectralNorm (blockMatrix A part 1) = 2 := by
    have hle : Matrix.spectralNorm (blockMatrix A part 1) ≤ 2 := by
      refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      have h1 : (∑ c : BlockCols part 1, x.ofLp c ^ 2) =
          x.ofLp ⟨2, rfl⟩ ^ 2 + x.ofLp ⟨3, rfl⟩ ^ 2 :=
        hsum_e₁ (fun c ↦ x.ofLp c ^ 2)
      have h2 : (∑ r : Fin 4, ((blockMatrix A part 1).toEuclideanLin x).ofLp r ^ 2) =
          (2 * x.ofLp ⟨2, rfl⟩) ^ 2 + (1 * x.ofLp ⟨3, rfl⟩) ^ 2 := by
        rw [Fin.sum_univ_four]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          blockMatrix_apply]
        rw [hsum_e₁ (fun c ↦ A 0 c.1 * x.ofLp c),
          hsum_e₁ (fun c ↦ A 1 c.1 * x.ofLp c),
          hsum_e₁ (fun c ↦ A 2 c.1 * x.ofLp c),
          hsum_e₁ (fun c ↦ A 3 c.1 * x.ofLp c)]
        simp [A]
      rw [h1, h2]
      nlinarith [sq_nonneg (x.ofLp ⟨2, rfl⟩), sq_nonneg (x.ofLp ⟨3, rfl⟩)]
    have hge : 2 ≤ Matrix.spectralNorm (blockMatrix A part 1) := by
      have hv := Matrix.norm_toEuclideanLin_le_spectralNorm (blockMatrix A part 1)
        (EuclideanSpace.single (⟨2, rfl⟩ : BlockCols part 1) (1 : ℝ))
      have h1 : ‖(EuclideanSpace.single (⟨2, rfl⟩ : BlockCols part 1) (1 : ℝ) :
          EuclideanSpace ℝ (BlockCols part 1))‖ = 1 := by simp
      have h2 : ‖(blockMatrix A part 1).toEuclideanLin
          (EuclideanSpace.single (⟨2, rfl⟩ : BlockCols part 1) (1 : ℝ))‖ = 2 := by
        have hsq : ‖(blockMatrix A part 1).toEuclideanLin
            (EuclideanSpace.single (⟨2, rfl⟩ : BlockCols part 1) (1 : ℝ))‖ ^ 2 =
            (2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp_rw [Real.norm_eq_abs, sq_abs]
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            blockMatrix_apply]
          rw [hsum_e₁ (fun c ↦ A 0 c.1 *
              (EuclideanSpace.single (⟨2, rfl⟩ : BlockCols part 1) (1 : ℝ)).ofLp c),
            hsum_e₁ (fun c ↦ A 1 c.1 *
              (EuclideanSpace.single (⟨2, rfl⟩ : BlockCols part 1) (1 : ℝ)).ofLp c),
            hsum_e₁ (fun c ↦ A 2 c.1 *
              (EuclideanSpace.single (⟨2, rfl⟩ : BlockCols part 1) (1 : ℝ)).ofLp c),
            hsum_e₁ (fun c ↦ A 3 c.1 *
              (EuclideanSpace.single (⟨2, rfl⟩ : BlockCols part 1) (1 : ℝ)).ofLp c)]
          simp [A, hne23]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]
      simpa [h1, h2] using hv
    exact le_antisymm hle hge
  have hU0_basis : Matrix.IsTopLeftSingularBasis (blockMatrix A part 0) 1 U₀ := by
    have hSV0 : (blockMatrix A part 0).singularValue 0 = 4 := by
      rw [Matrix.singularValue_zero_eq_spectralNorm, hV0_spec]
    have hSV1 : (blockMatrix A part 0).singularValue 1 = 3 := by
      have hcard0 : Fintype.card (BlockCols part 0) = 2 := by
        simpa using Fintype.card_congr e₀
      have hnorm : ‖blockMatrix A part 0‖ ^ 2 = 25 := by
        rw [frobenius_norm_sq_eq_sum_col]
        simp only [blockMatrix_apply]
        rw [hsum_e₀ (fun c ↦ ∑ r : Fin 4, A r c.1 ^ 2), Fin.sum_univ_four, Fin.sum_univ_four]
        simp [A]
        norm_num
      have h0 := Matrix.frobenius_norm_sub_truncatedSVD_sq (blockMatrix A part 0) 0
      rw [Matrix.truncatedSVD_zero, sub_zero, Finset.sum_filter] at h0
      have hmin0 : min 4 (Fintype.card (BlockCols part 0)) = 2 := by rw [hcard0]; simp
      have hsum_eq :
          (∑ j : Fin (min 4 (Fintype.card (BlockCols part 0))),
            if 0 ≤ (j : ℕ) then
              (Matrix.toEuclideanLin (blockMatrix A part 0)).singularValues j ^ 2
            else 0) =
          ∑ j : Fin 2,
            if 0 ≤ (j : ℕ) then (blockMatrix A part 0).singularValue j ^ 2 else 0 :=
        Fintype.sum_equiv (finCongr hmin0) _
          (fun j : Fin 2 ↦
            if 0 ≤ (j : ℕ) then (blockMatrix A part 0).singularValue j ^ 2 else 0)
          fun j ↦ by simp [Matrix.singularValue_def]
      change ‖blockMatrix A part 0‖ ^ 2 =
        ∑ j : Fin (min 4 (Fintype.card (BlockCols part 0))),
          if 0 ≤ (j : ℕ) then
            (Matrix.toEuclideanLin (blockMatrix A part 0)).singularValues j ^ 2
          else 0 at h0
      rw [hsum_eq, Fin.sum_univ_two] at h0
      have hsum : ‖blockMatrix A part 0‖ ^ 2 =
          (blockMatrix A part 0).singularValue 0 ^ 2 +
            (blockMatrix A part 0).singularValue 1 ^ 2 := by
        simpa using h0
      rw [hnorm, hSV0] at hsum
      have hsq : (blockMatrix A part 0).singularValue 1 ^ 2 = (3 : ℝ) ^ 2 := by linarith
      rw [← Real.sqrt_sq ((blockMatrix A part 0).singularValue_nonneg 1), hsq,
        Real.sqrt_sq (by norm_num)]
    have hVVt0 : blockMatrix A part 0 * (blockMatrix A part 0)ᵀ =
        Matrix.of fun r c : Fin 4 ↦
          if r = c then (![16, 9, 0, 0] : Fin 4 → ℝ) r else 0 := by
      ext r c
      rw [Matrix.mul_apply]
      simp only [blockMatrix_apply, Matrix.transpose_apply]
      rw [hsum_e₀ (fun j ↦ A r j.1 * A c j.1)]
      fin_cases r <;> fin_cases c <;> simp [A] <;> norm_num
    have hVtx0 : ∀ x : EuclideanSpace ℝ (Fin 4),
        ‖(blockMatrix A part 0)ᵀ.toEuclideanLin x‖ ^ 2 =
          (4 * x.ofLp 0) ^ 2 + (3 * x.ofLp 1) ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      rw [hsum_e₀ (fun c ↦ ((blockMatrix A part 0)ᵀ.toEuclideanLin x).ofLp c ^ 2)]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, blockMatrix_apply, Fin.sum_univ_four]
      simp [A]
    refine ⟨hU0_orth, ?_, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨16 • y, ?_⟩
      rw [hVVt0]
      ext r
      dsimp only [U₀]
      fin_cases r <;> simp [Matrix.mulVec, dotProduct]
    · rintro _ ⟨y, rfl⟩
      change (if 1 = 0 then 0 else (blockMatrix A part 0).singularValue (1 - 1)) *
          ‖U₀.toEuclideanLin y‖ ≤
        ‖(blockMatrix A part 0)ᵀ.toEuclideanLin (U₀.toEuclideanLin y)‖
      simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hSV0]
      rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, hVtx0,
        EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      simp [U₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
      ring_nf
      exact le_rfl
    · intro z hz
      have hz0 : z.ofLp 0 = 0 := by
        have hmem : U₀.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ)) ∈
            LinearMap.range U₀.toEuclideanLin := ⟨EuclideanSpace.single 0 1, rfl⟩
        have hinner := Submodule.inner_right_of_mem_orthogonal hmem hz
        simpa [U₀, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four, Function.swap] using hinner
      change ‖(blockMatrix A part 0)ᵀ.toEuclideanLin z‖ ≤
        (blockMatrix A part 0).singularValue 1 * ‖z‖
      rw [hSV1, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hVtx0,
        EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_four, hz0]
      nlinarith [sq_nonneg (z.ofLp 2), sq_nonneg (z.ofLp 3)]
  have hU1_basis : Matrix.IsTopLeftSingularBasis (blockMatrix A part 1) 1 U₁ := by
    have hSV0 : (blockMatrix A part 1).singularValue 0 = 2 := by
      rw [Matrix.singularValue_zero_eq_spectralNorm, hV1_spec]
    have hSV1 : (blockMatrix A part 1).singularValue 1 = 1 := by
      have hcard1 : Fintype.card (BlockCols part 1) = 2 := by
        simpa using Fintype.card_congr e₁
      have hnorm : ‖blockMatrix A part 1‖ ^ 2 = 5 := by
        rw [frobenius_norm_sq_eq_sum_col]
        simp only [blockMatrix_apply]
        rw [hsum_e₁ (fun c ↦ ∑ r : Fin 4, A r c.1 ^ 2), Fin.sum_univ_four, Fin.sum_univ_four]
        simp [A]
        norm_num
      have h0 := Matrix.frobenius_norm_sub_truncatedSVD_sq (blockMatrix A part 1) 0
      rw [Matrix.truncatedSVD_zero, sub_zero, Finset.sum_filter] at h0
      have hmin1 : min 4 (Fintype.card (BlockCols part 1)) = 2 := by rw [hcard1]; simp
      have hsum_eq :
          (∑ j : Fin (min 4 (Fintype.card (BlockCols part 1))),
            if 0 ≤ (j : ℕ) then
              (Matrix.toEuclideanLin (blockMatrix A part 1)).singularValues j ^ 2
            else 0) =
          ∑ j : Fin 2,
            if 0 ≤ (j : ℕ) then (blockMatrix A part 1).singularValue j ^ 2 else 0 :=
        Fintype.sum_equiv (finCongr hmin1) _
          (fun j : Fin 2 ↦
            if 0 ≤ (j : ℕ) then (blockMatrix A part 1).singularValue j ^ 2 else 0)
          fun j ↦ by simp [Matrix.singularValue_def]
      change ‖blockMatrix A part 1‖ ^ 2 =
        ∑ j : Fin (min 4 (Fintype.card (BlockCols part 1))),
          if 0 ≤ (j : ℕ) then
            (Matrix.toEuclideanLin (blockMatrix A part 1)).singularValues j ^ 2
          else 0 at h0
      rw [hsum_eq, Fin.sum_univ_two] at h0
      have hsum : ‖blockMatrix A part 1‖ ^ 2 =
          (blockMatrix A part 1).singularValue 0 ^ 2 +
            (blockMatrix A part 1).singularValue 1 ^ 2 := by
        simpa using h0
      rw [hnorm, hSV0] at hsum
      have hsq : (blockMatrix A part 1).singularValue 1 ^ 2 = 1 := by linarith
      rw [← Real.sqrt_sq ((blockMatrix A part 1).singularValue_nonneg 1), hsq, Real.sqrt_one]
    have hVVt1 : blockMatrix A part 1 * (blockMatrix A part 1)ᵀ =
        Matrix.of fun r c : Fin 4 ↦
          if r = c then (![0, 0, 4, 1] : Fin 4 → ℝ) r else 0 := by
      ext r c
      rw [Matrix.mul_apply]
      simp only [blockMatrix_apply, Matrix.transpose_apply]
      rw [hsum_e₁ (fun j ↦ A r j.1 * A c j.1)]
      fin_cases r <;> fin_cases c <;> simp [A]
      norm_num
    have hVtx1 : ∀ x : EuclideanSpace ℝ (Fin 4),
        ‖(blockMatrix A part 1)ᵀ.toEuclideanLin x‖ ^ 2 =
          (2 * x.ofLp 2) ^ 2 + (1 * x.ofLp 3) ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      rw [hsum_e₁ (fun c ↦ ((blockMatrix A part 1)ᵀ.toEuclideanLin x).ofLp c ^ 2)]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, blockMatrix_apply, Fin.sum_univ_four]
      simp [A]
    refine ⟨hU1_orth, ?_, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨4 • y, ?_⟩
      rw [hVVt1]
      ext r
      dsimp only [U₁]
      fin_cases r <;> simp [Matrix.mulVec, dotProduct]
    · rintro _ ⟨y, rfl⟩
      change (if 1 = 0 then 0 else (blockMatrix A part 1).singularValue (1 - 1)) *
          ‖U₁.toEuclideanLin y‖ ≤
        ‖(blockMatrix A part 1)ᵀ.toEuclideanLin (U₁.toEuclideanLin y)‖
      simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hSV0]
      rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, hVtx1,
        EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      simp [U₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
      ring_nf
      exact le_rfl
    · intro z hz
      have hz2 : z.ofLp 2 = 0 := by
        have hmem : U₁.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ)) ∈
            LinearMap.range U₁.toEuclideanLin := ⟨EuclideanSpace.single 0 1, rfl⟩
        have hinner := Submodule.inner_right_of_mem_orthogonal hmem hz
        simpa [U₁, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four, Function.swap] using hinner
      change ‖(blockMatrix A part 1)ᵀ.toEuclideanLin z‖ ≤
        (blockMatrix A part 1).singularValue 1 * ‖z‖
      rw [hSV1, one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hVtx1,
        EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_four, hz2]
      nlinarith [sq_nonneg (z.ofLp 0), sq_nonneg (z.ofLp 1)]
  have hU : ∀ i : Fin 2, Matrix.IsTopLeftSingularBasis (blockMatrix A part i) (d i) (U i) := by
    intro i
    fin_cases i
    · exact hU0_basis
    · exact hU1_basis
  have hUrank : (fun i : Fin 2 ↦ (U i).rank) = fun _ ↦ 1 := by
    ext i; fin_cases i
    · simpa [U] using hU0_orth.rank_eq_card
    · simpa [U] using hU1_orth.rank_eq_card
  have hσ : sortClusterPerm U = Equiv.refl (Fin 2) := by
    rw [sortClusterPerm_def, hUrank]
    exact Tuple.sort_eq_refl_iff_monotone.mpr fun _ _ _ ↦ le_rfl
  have hrank_cond : ∀ s : Fin 2,
      d (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A part d (sortClusterPerm U) greedyCSSP
          hd_card s.1 s.2).rank := by
    intro s
    set σ := sortClusterPerm U
    have hd_one : d (σ s) = 1 := rfl
    rw [hd_one]
    by_contra hlt
    have hzero : (partitionedCSSPProjectedBlock A part d σ greedyCSSP
        hd_card s.1 s.2).rank = 0 := by omega
    have hnot0 : ∀ V : Matrix (Fin 4) (BlockCols part (σ ⟨s.1, s.2⟩)) ℝ,
        (∃ r₀ j₀, V r₀ j₀ ≠ 0) → V.rank ≠ 0 := by
      intro V ⟨r₀, j₀, hrj⟩ hrk0
      have hmem : V *ᵥ Pi.single j₀ (1 : ℝ) ∈ LinearMap.range V.mulVecLin := ⟨_, rfl⟩
      have hbot : LinearMap.range V.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hrk0
      rw [hbot, Submodule.mem_bot] at hmem
      have hcoord := congrFun hmem r₀
      simp [Matrix.mulVec_single, hrj] at hcoord
    refine hnot0 (partitionedCSSPProjectedBlock A part d σ greedyCSSP hd_card s.1 s.2)
      ?_ hzero
    rcases s with ⟨s, hs⟩
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · refine ⟨0, ⟨0, by rw [hσ]; rfl⟩, ?_⟩
      have hC0 : partitionedCSSPPrevMatrix A part d σ greedyCSSP hd_card 0 (Nat.zero_le 2) = 0 := by
        ext r' ⟨t, _⟩; exact Fin.elim0 t
      rw [partitionedCSSPProjectedBlock_def, hC0, Matrix.zero_mul, sub_zero, Matrix.one_mul]
      simp [A]
    · refine ⟨2, ⟨2, by rw [hσ]; rfl⟩, ?_⟩
      set C_prev := partitionedCSSPPrevMatrix A part d σ greedyCSSP hd_card 1 (by decide : 1 ≤ 2)
      have hcol2 : ∀ p, C_prev 2 p = 0 := by
        intro ⟨t, c⟩
        have ht0 : t = 0 := Subsingleton.elim t 0
        subst ht0
        have hC_eq : C_prev 2 ⟨0, c⟩ = A 2
            (partitionedCSSPLocalIdx A part d σ greedyCSSP hd_card 0 (by decide) c).1 := by
          dsimp only [C_prev]
          rw [show (0 : Fin 1) = Fin.last 0 from rfl,
            partitionedCSSPPrevMatrix_succ_last, partitionedCSSPLocalMatrix_def]
          simp [blockMatrix_apply]
        rw [hC_eq]
        have hj_part : part (partitionedCSSPLocalIdx A part d σ greedyCSSP
            hd_card 0 (by decide) c).1 = 0 := by
          simpa [hσ] using (partitionedCSSPLocalIdx A part d σ greedyCSSP
            hd_card 0 (by decide) c).2
        generalize (partitionedCSSPLocalIdx A part d σ greedyCSSP
          hd_card 0 (by decide) c).1 = j at hj_part
        fin_cases j
        · simp [A]
        · simp [A]
        · exact absurd hj_part (by decide)
        · exact absurd hj_part (by decide)
      have hproj22 : ((1 : Matrix (Fin 4) (Fin 4) ℝ) - C_prev * C_prev.pinv) 2 2 = 1 := by
        simp [Matrix.mul_apply, hcol2]
      rw [partitionedCSSPProjectedBlock_def, Matrix.mul_apply]
      simp only [blockMatrix_apply]
      change ∑ j : Fin 4,
        ((1 : Matrix (Fin 4) (Fin 4) ℝ) - C_prev * C_prev.pinv) 2 j * A j 2 ≠ 0
      rw [Finset.sum_eq_single 2]
      · rw [hproj22]
        simp [A]
      · intro j _ hj
        fin_cases j
        · simp [A]
        · simp [A]
        · exact absurd rfl hj
        · simp [A]
      · intro h; exact absurd (Finset.mem_univ 2) h
  refine ⟨A, part, d, hd_card, U, hArank, hd_prop, hU, hrank_cond, ?_⟩
  have hfull := (partitionedCSSP_rank_eq A part d hd_card U greedyCSSP
    greedyCSSP_isValid hrank_cond).1
  rw [Fintype.card_sigma] at hfull
  simpa [d] using hfull

end CombinedErrorBound

end Papers.arxiv_2403_00121
