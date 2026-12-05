module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Characterizing GSVD by singular
   value expansion of linear operators and its computation", arXiv:2404.00655 (v1),
   https://arxiv.org/abs/2404.00655. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00655.Defs

import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Generalized Golub–Kahan Bidiagonalization Krylov Bases and Termination

This module develops the theory of the generalized Golub–Kahan bidiagonalization (`gGKB`)
iteration in Section 4 of `arXiv:2404.00655v1` under standard Lean axioms:

1. **Minimum-norm least-squares characterization of $M^\dag \bar{s}$** (`\label{ls_gGKB}`):
   `pinv_mulVec_isMinNormLeastSquares`.
2. **Range invariance, vector/matrix `gGKB` recurrences, and coordinate equivalence**
   (`\label{GKB_1}`, `\label{GKB_2}`, `\label{GKB_3}`, `\label{eq:GKB_matForm}`, Remark 4.1):
   `ggkb_mem_range`, `ggkb_step_relations`, `ggkb_threeTerm_V`, `ggkb_matrix_relations`, and
   `ggkb_coord_equiv`.
3. **Orthonormality and Krylov subspace generation** (`Proposition 4.1`, `\label{prop:gGKB1}`):
   `ggkb_orthonormal_and_krylov`, proved via the exact correspondence between coordinate `gGKB`
   and symmetric three-term Lanczos on $C C^\top$.
4. **Vector degree with respect to a square matrix** (`Lemma 4.1`, `\label{lem:deg}`):
   `vectorDegree`, `vectorDegree_def`, `vectorDegree_eq_sInf`, `activeGSVDEigenvalues`,
   `activeGSVDEigenvalues_def`, `numNonzeroGSVDProj`, `numNonzeroGSVDProj_def`, and
   `vectorDegree_eq_numNonzeroProj`.
5. **Exact finite termination of `gGKB` at the active GSVD spectral count** (`Theorem 4.1`,
   `\label{thm:gGKB_terminate}`): `ggkbTermIdx`, `ggkbTermIdx_def`, `ggkbTermIdx_le_min`,
   `ggkbTermIdx_spec`, `ggkb_ne_zero_of_lt_ggkbTermIdx`, and `ggkbTermIdx_eq_numNonzeroProj`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2404.00655v1`),
Section 4 (`\label{sec4}`, `\label{ls_gGKB}`, `\label{prop:gGKB1}`, `\label{eq:GKB_matForm}`,
`\label{thm:gGKB_terminate}`, `\label{lem:deg}`).
-/

public section

namespace Papers.arxiv_2404_00655

open Polynomial
open scoped Matrix

/-! ### 1. Minimum-Norm Least-Squares Characterization of $M^\dag \bar{s}$ (`\label{ls_gGKB}`) -/

/-- Equation (4.4) (`\label{ls_gGKB}`): for any `M : Matrix (Fin n) (Fin n) ℝ` and
`sbar : Fin n → ℝ`, `s0 := M.pinv *ᵥ sbar` minimizes the Euclidean residual
`‖WithLp.toLp 2 (M *ᵥ s - sbar)‖` over all `s : Fin n → ℝ`, and among all minimizers has
minimum Euclidean norm `‖WithLp.toLp 2 s0‖ ≤ ‖WithLp.toLp 2 s‖`. -/
theorem pinv_mulVec_isMinNormLeastSquares {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (sbar : Fin n → ℝ) :
    let s0 := M.pinv *ᵥ sbar
    (∀ s : Fin n → ℝ,
      ‖WithLp.toLp 2 (M *ᵥ s0 - sbar)‖ ≤ ‖WithLp.toLp 2 (M *ᵥ s - sbar)‖) ∧
    (∀ s : Fin n → ℝ,
      (∀ t : Fin n → ℝ,
        ‖WithLp.toLp 2 (M *ᵥ s - sbar)‖ ≤ ‖WithLp.toLp 2 (M *ᵥ t - sbar)‖) →
      ‖WithLp.toLp 2 s0‖ ≤ ‖WithLp.toLp 2 s‖) := by
  intro s0; let bEu : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 sbar
  have hpinv : M.pinv.toEuclideanLin bEu = WithLp.toLp 2 s0 := WithLp.ofLp_injective 2 rfl
  have hls : M.IsLeastSquaresSol bEu (WithLp.toLp 2 s0) := by
    rw [← hpinv]; exact Matrix.isLeastSquaresSol_pinv M bEu
  refine ⟨fun s ↦ ?_, fun s hs ↦ ?_⟩
  · simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, bEu] using hls (WithLp.toLp 2 s)
  · have hls_s : M.IsLeastSquaresSol bEu (WithLp.toLp 2 s) := fun y ↦ by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, bEu] using hs y.ofLp
    simpa [hpinv] using Matrix.norm_pinv_toEuclideanLin_le hls_s

/-! ### 2. Range Invariance, Matrix-Form `gGKB` Relations, and Coordinate Equivalence -/

private lemma pinv_mulVec_mem_range {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (y : Fin n → ℝ) : M.pinv *ᵥ y ∈ LinearMap.range M.mulVecLin := by
  have hfact : M.pinv = M * (M.pinvᴴ * M.pinv) := calc
    M.pinv = M.pinv * M * M.pinv := (Matrix.pinv_mul_self_mul_pinv M).symm
    _ = (M.pinv * M)ᴴ * M.pinv := by rw [(Matrix.isHermitian_pinv_mul M).eq]
    _ = M * (M.pinvᴴ * M.pinv) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq,
        Matrix.mul_assoc]
  exact ⟨(M.pinvᴴ * M.pinv) *ᵥ y, by
    change M *ᵥ ((M.pinvᴴ * M.pinv) *ᵥ y) = M.pinv *ᵥ y; rw [Matrix.mulVec_mulVec, ← hfact]⟩

private lemma eq_zero_of_mNorm_eq_zero_of_mem_range {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {v : Fin n → ℝ} (hv : v ∈ LinearMap.range M.mulVecLin)
    (hnorm : mNorm M v = 0) : v = 0 := by
  rcases hv with ⟨z, rfl⟩; dsimp only [Matrix.mulVecLin_apply] at hnorm ⊢
  have hnn : 0 ≤ dotProduct (M *ᵥ z) (M *ᵥ (M *ᵥ z)) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_nonneg (M.mulVecLin z)
  rw [mNorm_def, mInner_def, Real.sqrt_eq_zero hnn] at hnorm
  have hMz : M *ᵥ (M *ᵥ z) = 0 :=
    (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hM).mp (by simpa [star_trivial] using hnorm)
  exact dotProduct_self_eq_zero.mp <| by
    rw [← Matrix.dotProduct_transpose_mulVec M z (M *ᵥ z), hM.isHermitian.isSymm.eq,
      hMz, dotProduct_zero]

private lemma eq_zero_of_mNorm_eq_zero_of_posDef {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) {u : Fin m → ℝ} (hnorm : mNorm G u = 0) : u = 0 := by
  by_contra hu
  have hpos : 0 < dotProduct u (G *ᵥ u) := by simpa [star_trivial] using hG.dotProduct_mulVec_pos hu
  rw [mNorm_def, mInner_def, Real.sqrt_eq_zero hpos.le] at hnorm; linarith

/-- Range invariance for `gGKB` (`Proposition 4.1` and `Remark 4.1`): when `M.PosSemidef`,
every right iterate `ggkbV A M G b i` lies in `LinearMap.range M.mulVecLin`, and when either
`G.PosDef` or `A` maps `range M` into `range G` with `b ∈ range G`, every left iterate
`ggkbU A M G b i` lies in `LinearMap.range G.mulVecLin`. -/
theorem ggkb_mem_range {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (G : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    ggkbV A M G b i ∈ LinearMap.range M.mulVecLin ∧
      (G.PosDef → ggkbU A M G b i ∈ LinearMap.range G.mulVecLin) ∧
      ((∀ v ∈ LinearMap.range M.mulVecLin, A *ᵥ v ∈ LinearMap.range G.mulVecLin) →
        b ∈ LinearMap.range G.mulVecLin → ggkbU A M G b i ∈ LinearMap.range G.mulVecLin) := by
  have hv : ∀ j : ℕ, ggkbV A M G b j ∈ LinearMap.range M.mulVecLin := fun j ↦ by
    induction j with
    | zero =>
      rw [ggkbV_zero]; dsimp only; split_ifs
      exacts [Submodule.zero_mem _, Submodule.smul_mem _ _
        (pinv_mulVec_mem_range hM.isHermitian.isSymm _)]
    | succ j ih =>
      rw [ggkbV_succ]; dsimp only; split_ifs
      exacts [Submodule.zero_mem _, Submodule.smul_mem _ _ (Submodule.sub_mem _
        (pinv_mulVec_mem_range hM.isHermitian.isSymm _) (Submodule.smul_mem _ _ ih))]
  refine ⟨hv i, fun hG ↦ ⟨G⁻¹ *ᵥ ggkbU A M G b i, ?_⟩, fun hAG hb ↦ ?_⟩
  · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      G.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit), Matrix.one_mulVec]
  · induction i with
    | zero => rw [ggkbU_zero]; split_ifs <;>
        [exact Submodule.zero_mem _; exact Submodule.smul_mem _ _ hb]
    | succ j ih =>
      rw [ggkbU_succ]; dsimp only; split_ifs
      exacts [Submodule.zero_mem _,
        Submodule.smul_mem _ _ (Submodule.sub_mem _ (hAG _ (hv j)) (Submodule.smul_mem _ _ ih))]

/-- Vector-form `gGKB` recurrence identities (`\label{GKB_2}`): when `M.PosSemidef` and `G.PosDef`,
the normalized iterates satisfy $\beta_1 u_1 = b$, $A v_i = \alpha_i u_i + \beta_{i+1} u_{i+1}$,
and $M^\dag A^\top G u_i = \beta_i v_{i-1} + \alpha_i v_i$ at every step `i : ℕ`. -/
theorem ggkb_step_relations {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (b : Fin m → ℝ) :
    ggkbBeta A M G b 0 • ggkbU A M G b 0 = b ∧
      ∀ i : ℕ,
        A *ᵥ ggkbV A M G b i =
          ggkbAlpha A M G b i • ggkbU A M G b i +
            ggkbBeta A M G b (i + 1) • ggkbU A M G b (i + 1) ∧
        M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ ggkbU A M G b i)) =
          (if i = 0 then 0 else ggkbBeta A M G b i • ggkbV A M G b (i - 1)) +
            ggkbAlpha A M G b i • ggkbV A M G b i := by
  refine ⟨?_, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [ggkbBeta_zero, ggkbU_zero]; split_ifs with h0
    exacts [by rw [h0, zero_smul, (eq_zero_of_mNorm_eq_zero_of_posDef hG h0).symm],
      smul_inv_smul₀ h0 b]
  · rw [ggkbU_succ]; dsimp only; split_ifs with h0
    · rw [h0, zero_smul, add_zero]; rw [ggkbBeta_succ] at h0
      exact sub_eq_zero.mp (eq_zero_of_mNorm_eq_zero_of_posDef hG h0)
    · rw [smul_inv_smul₀ h0, add_sub_cancel]
  · rcases i with _ | k
    · simp only [↓reduceIte, zero_add, ggkbV_zero]; split_ifs with h0
      · simp only [ggkbAlpha_zero, h0, zero_smul]
        exact eq_zero_of_mNorm_eq_zero_of_mem_range hM
          (pinv_mulVec_mem_range hM.isHermitian.isSymm _) h0
      · exact (smul_inv_smul₀ h0 _).symm
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ggkbV_succ]; split_ifs with h0
      · have hmem : M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ ggkbU A M G b (k + 1))) -
            ggkbBeta A M G b (k + 1) • ggkbV A M G b k ∈ LinearMap.range M.mulVecLin :=
          Submodule.sub_mem _ (pinv_mulVec_mem_range hM.isHermitian.isSymm _)
            (Submodule.smul_mem _ _ (ggkb_mem_range hM G b k).1)
        rw [h0, zero_smul, add_zero,
          sub_eq_zero.mp (eq_zero_of_mNorm_eq_zero_of_mem_range hM hmem h0)]
      · rw [smul_inv_smul₀ h0, add_sub_cancel]

/-- Three-term Lanczos-type recurrence satisfied by the right `gGKB` vectors
$v_{i+1} = \mathrm{ggkbV}\ A\ M\ G\ b\ i$ under the operator $M^\dag A^\top G A$. -/
theorem ggkb_threeTerm_V {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (b : Fin m → ℝ) (i : ℕ) :
    (M.pinv * Aᵀ * G * A) *ᵥ ggkbV A M G b i =
      (if i = 0 then 0
        else (ggkbAlpha A M G b i * ggkbBeta A M G b i) • ggkbV A M G b (i - 1)) +
      (ggkbAlpha A M G b i ^ 2 + ggkbBeta A M G b (i + 1) ^ 2) • ggkbV A M G b i +
      (ggkbAlpha A M G b (i + 1) * ggkbBeta A M G b (i + 1)) • ggkbV A M G b (i + 1) := by
  obtain ⟨_, hstep⟩ := ggkb_step_relations hM hG b
  obtain ⟨hAV, hAtU⟩ := hstep i; obtain ⟨_, hAtU_succ⟩ := hstep (i + 1)
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hAtU_succ
  rw [show (M.pinv * Aᵀ * G * A) *ᵥ ggkbV A M G b i =
      M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ (A *ᵥ ggkbV A M G b i))) by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc], hAV]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hAtU, hAtU_succ]
  split_ifs <;> (simp only [zero_add, smul_add, smul_smul, sq, add_smul, mul_comm]; abel)

private lemma ggkbBidiag_apply_ne {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (i : Fin (k + 1)) (j : Fin k) (h1 : i.1 ≠ j.1) (h2 : i.1 ≠ j.1 + 1) :
    ggkbBidiag A M G b k i j = 0 := by
  rw [ggkbBidiag_def, Matrix.lsqrBidiagMatrix_def, Matrix.of_apply]
  split_ifs; exacts [Matrix.lowerBidiag_apply_ne _ _ ⟨h1, h2⟩, absurd (by omega) h2, rfl]

private lemma ggkbBidiag_apply_succ {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (j : Fin k) : ggkbBidiag A M G b k j.succ j = ggkbBeta A M G b (j.1 + 1) := by
  rw [ggkbBidiag_def, Matrix.lsqrBidiagMatrix_def, Matrix.of_apply]
  split_ifs with hr hlast
  · exact Matrix.lowerBidiag_apply_of_eq_add_one _ _ rfl
  · exact congrArg (ggkbBeta A M G b) hlast.symm
  · exfalso; simp only [Fin.val_succ] at hr; omega

private lemma mul_lowerBidiag_transpose_apply {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ)
    (α : Fin k → ℝ) (β : Fin (k - 1) → ℝ) (r : Fin m) (c : Fin k) :
    (V * (Matrix.lowerBidiag α β)ᵀ) r c =
      V r c * α c +
        if hc0 : 0 < c.1 then V r ⟨c.1 - 1, by omega⟩ * β ⟨c.1 - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]; by_cases hc0 : 0 < c.1
  · simp only [hc0, ↓reduceDIte]; let cm : Fin k := ⟨c.1 - 1, by omega⟩
    have hcm_ne : cm ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [cm] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), Finset.sum_eq_single cm (fun s hs hne ↦ by
      rw [Matrix.transpose_apply, Matrix.lowerBidiag_apply_ne _ _ ⟨fun h ↦ (Finset.mem_erase.mp
        hs).1 (Fin.ext h.symm), fun h ↦ hne (Fin.ext (by dsimp [cm]; omega))⟩, mul_zero])
      (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hcm_ne, Finset.mem_univ cm⟩) h)]
    simp only [Matrix.transpose_apply, Matrix.lowerBidiag_apply_self]
    rw [Matrix.lowerBidiag_apply_of_eq_add_one _ _ (by dsimp [cm]; omega)]
  · simp only [hc0, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single c (fun s _ hs ↦ by
      have hs_ne : s.1 ≠ 0 := fun h ↦ hs (Fin.ext (by omega))
      rw [Matrix.transpose_apply, Matrix.lowerBidiag_apply_ne _ _ ⟨by omega, by omega⟩, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ c) h)]; simp

/-- Matrix-form `gGKB` relations (`\label{eq:GKB_matForm}`, Eqs. (4.5a), (4.5b), and (4.5c)):
for `M.PosSemidef`, `G.PosDef`, and every `k : ℕ`:
- `ggkbBeta A M G b 0 • ggkbU A M G b 0 = b`,
- `A * ggkbVMat A M G b k = ggkbUMat A M G b (k + 1) * ggkbBidiag A M G b k`, and
- `M.pinv * Aᵀ * G * ggkbUMat A M G b (k + 1) = ggkbVMat A M G b k * (ggkbBidiag A M G b k)ᵀ +`
  `ggkbAlpha A M G b k • Matrix.vecMulVec (ggkbV A M G b k) (Pi.single (Fin.last k) 1)`. -/
theorem ggkb_matrix_relations {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (b : Fin m → ℝ) (k : ℕ) :
    ggkbBeta A M G b 0 • ggkbU A M G b 0 = b ∧
      A * ggkbVMat A M G b k = ggkbUMat A M G b (k + 1) * ggkbBidiag A M G b k ∧
      M.pinv * Aᵀ * G * ggkbUMat A M G b (k + 1) =
        ggkbVMat A M G b k * (ggkbBidiag A M G b k)ᵀ +
          ggkbAlpha A M G b k •
            Matrix.vecMulVec (ggkbV A M G b k) (Pi.single (Fin.last k) 1) := by
  obtain ⟨hb0, hstep⟩ := ggkb_step_relations hM hG b; refine ⟨hb0, ?_, ?_⟩
  · ext r c; have hcol := congrFun (hstep c.1).1 r
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcol
    change ∑ j, A r j * ggkbVMat A M G b k j c = _; simp_rw [ggkbVMat_apply]
    rw [hcol, Matrix.mul_apply]
    have hne : c.succ ≠ c.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c.castSucc),
      Finset.sum_eq_single c.succ (fun s hs hns ↦ by
        rw [ggkbBidiag_apply_ne _ _ _ _ s c (fun h ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h))
          (fun h ↦ hns (Fin.ext h)), mul_zero])
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c.succ⟩) h)]
    simp only [ggkbUMat_apply, Fin.val_castSucc, Fin.val_succ, ggkbBidiag_def,
      Matrix.lsqrBidiagMatrix_apply_castSucc, Matrix.lowerBidiag_apply_self, ggkbBidiag_apply_succ]
    ring
  · ext r c; have hcol := congrFun (hstep c.1).2 r
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc M.pinv]
      at hcol
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcol
    change ∑ j, (M.pinv * Aᵀ * G) r j * ggkbUMat A M G b (k + 1) j c = _; simp_rw [ggkbUMat_apply]
    rw [hcol, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    induction c using Fin.lastCases with
    | last =>
      simp only [Fin.val_last, Pi.single_eq_same, mul_one, Matrix.mul_apply]
      rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
      simp only [hk.ne', ↓reduceIte]; let km : Fin k := ⟨k - 1, by omega⟩
      rw [Finset.sum_eq_single km (fun s _ hs ↦ by
        rw [Matrix.transpose_apply, ggkbBidiag_def, Matrix.lsqrBidiagMatrix_apply_last_ne _ _ _
          (fun h ↦ hs (Fin.ext (by dsimp [km]; omega))), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ km) h), Matrix.transpose_apply, ggkbBidiag_def,
        Matrix.lsqrBidiagMatrix_apply_last_last hk]
      simp only [ggkbVMat_apply, Pi.smul_apply, smul_eq_mul]; dsimp [km]; ring
    | cast j =>
      simp only [Fin.val_castSucc, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), mul_zero, add_zero]
      rw [show (ggkbVMat A M G b k * (ggkbBidiag A M G b k)ᵀ) r j.castSucc =
          (ggkbVMat A M G b k * (Matrix.lowerBidiag (fun s : Fin k ↦ ggkbAlpha A M G b s.1)
            (fun s : Fin (k - 1) ↦ ggkbBeta A M G b (s.1 + 1)))ᵀ) r j by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, ggkbBidiag_def,
            Matrix.lsqrBidiagMatrix_apply_castSucc], mul_lowerBidiag_transpose_apply]
      by_cases hj0 : j.1 = 0; · simp [hj0, mul_comm]
      have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      simp only [hj0, ↓reduceIte, hj_pos, ↓reduceDIte, ggkbVMat_apply, Pi.smul_apply,
        smul_eq_mul, Nat.sub_add_cancel hj_pos]; ring

private lemma pinv_eq_mul_transpose_of_range {n r : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    {W_r : Matrix (Fin n) (Fin r) ℝ} (hW : IsMOrthonormalCols M W_r)
    (hrange : LinearMap.range W_r.mulVecLin = LinearMap.range M.mulVecLin) :
    M.pinv = W_r * W_rᵀ := by
  let Q : Matrix (Fin n) (Fin n) ℝ := W_r * W_rᵀ * M
  have hQM : Q * M = M := Matrix.toLin'.injective <| LinearMap.ext fun u ↦ by
    rcases (hrange ▸ ⟨u, rfl⟩ : M *ᵥ u ∈ LinearMap.range W_r.mulVecLin) with ⟨c, hc⟩
    change W_r *ᵥ c = M *ᵥ u at hc; change (Q * M) *ᵥ u = M *ᵥ u
    rw [← Matrix.mulVec_mulVec, ← hc]; dsimp only [Q]
    rw [Matrix.mulVec_mulVec, show W_r * W_rᵀ * M * W_r = W_r * (W_rᵀ * M * W_r) by
      simp only [Matrix.mul_assoc], hW.2, Matrix.mul_one, hc]
  have hQT : Qᵀ = M * W_r * W_rᵀ := by
    simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, hM.eq, Matrix.mul_assoc]
  have hQ_symm : Qᵀ = Q := by
    have hQQT : Q * Qᵀ = Qᵀ := by simp only [hQT, ← Matrix.mul_assoc, hQM]
    conv_rhs => rw [← Matrix.transpose_transpose Q, ← hQQT, Matrix.transpose_mul,
      Matrix.transpose_transpose, hQQT]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← hQT, hQ_symm, hQM]
  · rw [show (W_r * W_rᵀ) * M * (W_r * W_rᵀ) = W_r * (W_rᵀ * M * W_r) * W_rᵀ by
      simp only [Matrix.mul_assoc], hW.2, Matrix.mul_one]
  · change (M * (W_r * W_rᵀ))ᴴ = _; rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.mul_assoc, ← hQT, Matrix.transpose_transpose, hQ_symm]
  · change (W_r * W_rᵀ * M)ᴴ = _; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hQ_symm

private lemma right_inv_of_transpose_mul_mul_eq_one {m : ℕ}
    {Z G : Matrix (Fin m) (Fin m) ℝ} (hZ : Zᵀ * G * Z = 1) : Z * Zᵀ * G = 1 := by
  have hdet1 : Zᵀ.det * G.det * Z.det = 1 := by simpa [Matrix.det_mul] using congrArg Matrix.det hZ
  have hdet := (Matrix.isUnit_iff_isUnit_det Z).mp <| (Matrix.isUnit_iff_isUnit_det Z).mpr
    (isUnit_iff_exists_inv.mpr ⟨Zᵀ.det * G.det, by linear_combination hdet1⟩)
  have hZ_inv : Z⁻¹ = Zᵀ * G := by
    rw [← Matrix.one_mul Z⁻¹, ← hZ, Matrix.mul_assoc, Z.mul_nonsing_inv hdet, Matrix.mul_one]
  rw [Matrix.mul_assoc, ← hZ_inv, Z.mul_nonsing_inv hdet]

private lemma mNorm_mulVec_eq_one {p q : ℕ} (W : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin p) (Fin q) ℝ) (h : Xᵀ * W * X = 1) (y : Fin q → ℝ) :
    mNorm W (X *ᵥ y) = mNorm 1 y := by
  simp only [mNorm_def, mInner_def, Matrix.one_mulVec]
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h, Matrix.one_mulVec]

/-- Coordinate equivalence (`\label{GKB_3}`): under an `M`-orthonormal basis `W_r` of
$\mathcal{R}(M)$ (`IsMOrthonormalCols M W_r` and `range W_r = range M`) and a `G`-orthonormal
basis `Z` (`Zᵀ * G * Z = 1`, `G.PosDef`), the `gGKB` iterates for `(A, M, G, b)` are the
coordinate images under `Z` and `W_r` of the standard `gGKB` iterates for
`C := Zᵀ * G * A * W_r` starting at `bbar := Zᵀ *ᵥ (G *ᵥ b)`. -/
theorem ggkb_coord_equiv {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {W_r : Matrix (Fin n) (Fin r) ℝ} (hW : IsMOrthonormalCols M W_r)
    (hrange : LinearMap.range W_r.mulVecLin = LinearMap.range M.mulVecLin)
    {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : Zᵀ * G * Z = 1) (b : Fin m → ℝ) (i : ℕ) :
    let C : Matrix (Fin m) (Fin r) ℝ := Zᵀ * G * A * W_r
    let bbar : Fin m → ℝ := Zᵀ *ᵥ (G *ᵥ b)
    ggkbBeta A M G b i = ggkbBeta C 1 1 bbar i ∧
      ggkbU A M G b i = Z *ᵥ ggkbU C 1 1 bbar i ∧
      ggkbAlpha A M G b i = ggkbAlpha C 1 1 bbar i ∧
      ggkbV A M G b i = W_r *ᵥ ggkbV C 1 1 bbar i := by
  intro C bbar
  have hZZtG : Z * Zᵀ * G = 1 := right_inv_of_transpose_mul_mul_eq_one hZ
  have hMpinv : M.pinv = W_r * W_rᵀ := pinv_eq_mul_transpose_of_range hM hW hrange
  have hmNorm_Z := mNorm_mulVec_eq_one G Z hZ; have hmNorm_W := mNorm_mulVec_eq_one M W_r hW.2
  have hCt_mul : ∀ y : Fin m → ℝ, M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ (Z *ᵥ y))) = W_r *ᵥ (Cᵀ *ᵥ y) := fun y ↦ by
    rw [hMpinv, show Cᵀ = W_rᵀ * Aᵀ * G * Z by
      simp [C, Matrix.transpose_mul, hG.isHermitian.isSymm.eq, Matrix.mul_assoc]]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  induction i with
  | zero =>
    have hb_eq : b = Z *ᵥ bbar := by
      simp only [bbar, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hZZtG, Matrix.one_mulVec]
    have hβ : ggkbBeta A M G b 0 = ggkbBeta C 1 1 bbar 0 := by
      rw [ggkbBeta_zero, ggkbBeta_zero, hb_eq, hmNorm_Z]
    have hu : ggkbU A M G b 0 = Z *ᵥ ggkbU C 1 1 bbar 0 := by
      rw [ggkbU_zero, ggkbU_zero, ← ggkbBeta_zero A M G b, ← ggkbBeta_zero C 1 1 bbar, hβ]
      split_ifs <;> [simp; (nth_rw 1 [hb_eq]; rw [Matrix.mulVec_smul])]
    have hs_eq : M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ ggkbU A M G b 0)) =
        W_r *ᵥ (Cᵀ *ᵥ ggkbU C 1 1 bbar 0) := by rw [hu, hCt_mul]
    have hα : ggkbAlpha A M G b 0 = ggkbAlpha C 1 1 bbar 0 := by
      rw [ggkbAlpha_zero, ggkbAlpha_zero, hs_eq, hmNorm_W, Matrix.pinv_one, Matrix.one_mulVec,
        Matrix.one_mulVec]
    refine ⟨hβ, hu, hα, ?_⟩; rw [ggkbV_zero, ggkbV_zero]; dsimp only
    rw [hs_eq, hmNorm_W, Matrix.pinv_one, Matrix.one_mulVec, Matrix.one_mulVec]
    split_ifs <;> simp [Matrix.mulVec_smul]
  | succ i ih =>
    obtain ⟨_, hu_i, hα_i, hv_i⟩ := ih
    have hq_eq : A *ᵥ ggkbV A M G b i - ggkbAlpha A M G b i • ggkbU A M G b i =
        Z *ᵥ (C *ᵥ ggkbV C 1 1 bbar i - ggkbAlpha C 1 1 bbar i • ggkbU C 1 1 bbar i) := by
      rw [hv_i, hu_i, hα_i, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        show A * W_r = Z * C by simp only [C, ← Matrix.mul_assoc, hZZtG, Matrix.one_mul],
        ← Matrix.mulVec_mulVec]
    have hβ : ggkbBeta A M G b (i + 1) = ggkbBeta C 1 1 bbar (i + 1) := by
      rw [ggkbBeta_succ, ggkbBeta_succ, hq_eq, hmNorm_Z]
    have hu : ggkbU A M G b (i + 1) = Z *ᵥ ggkbU C 1 1 bbar (i + 1) := by
      rw [ggkbU_succ, ggkbU_succ]; dsimp only; rw [hβ, hq_eq]
      split_ifs <;> simp [Matrix.mulVec_smul]
    have hs_eq : M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ ggkbU A M G b (i + 1))) -
          ggkbBeta A M G b (i + 1) • ggkbV A M G b i =
        W_r *ᵥ ((1 : Matrix (Fin r) (Fin r) ℝ).pinv *ᵥ
          (Cᵀ *ᵥ ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ ggkbU C 1 1 bbar (i + 1))) -
          ggkbBeta C 1 1 bbar (i + 1) • ggkbV C 1 1 bbar i) := by
      rw [hu, hβ, hv_i, hCt_mul, Matrix.pinv_one, Matrix.one_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_sub, Matrix.mulVec_smul]
    have hα : ggkbAlpha A M G b (i + 1) = ggkbAlpha C 1 1 bbar (i + 1) := by
      rw [ggkbAlpha_succ, ggkbAlpha_succ, hs_eq, hmNorm_W]
    refine ⟨hβ, hu, hα, ?_⟩
    rw [ggkbV_succ, ggkbV_succ]; dsimp only; rw [hα, hs_eq]; split_ifs <;> simp [Matrix.mulVec_smul]

/-! ### 3. Proposition 4.1: Orthonormality and Krylov Subspaces (`\label{prop:gGKB1}`) -/

private lemma exists_mOrthonormal_basis {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    ∃ (r : ℕ) (W_r : Matrix (Fin n) (Fin r) ℝ),
      IsMOrthonormalCols M W_r ∧ LinearMap.range W_r.mulVecLin = LinearMap.range M.mulVecLin := by
  classical
  let hH := hM.isHermitian; let ev := hH.eigenvalues
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let PosIdx := {i : Fin n // 0 < ev i}; let r := Fintype.card PosIdx
  let e : Fin r ≃ PosIdx := (Fintype.equivFin PosIdx).symm
  let W_r : Matrix (Fin n) (Fin r) ℝ :=
    Matrix.of fun row j ↦ U row (e j).1 * (Real.sqrt (ev (e j).1))⁻¹
  have hU_orth : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hM_eq : M = U * Matrix.diagonal ev * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hUtW : ∀ i : Fin n, ∀ j : Fin r,
      (Uᵀ * W_r) i j = if i = (e j).1 then (Real.sqrt (ev (e j).1))⁻¹ else 0 := fun i j ↦ by
    have h := congrFun (congrFun hU_orth i) (e j).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, W_r, Matrix.of_apply,
      ← mul_assoc, ← Finset.sum_mul] at h ⊢
    rw [h]; split_ifs <;> simp
  have hDiagUtW : ∀ i : Fin n, ∀ j : Fin r,
      (Matrix.diagonal ev * (Uᵀ * W_r)) i j =
        if i = (e j).1 then ev (e j).1 * (Real.sqrt (ev (e j).1))⁻¹ else 0 := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, hUtW]; split_ifs with h <;> simp [h]
  have hMW : ∀ row : Fin n, ∀ j : Fin r, (M * W_r) row j = ev (e j).1 * W_r row j :=
    fun row j ↦ by
      rw [hM_eq, show U * Matrix.diagonal ev * Uᵀ * W_r = U * (Matrix.diagonal ev * (Uᵀ * W_r)) by
        simp only [Matrix.mul_assoc], Matrix.mul_apply]
      simp only [hDiagUtW, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        W_r, Matrix.of_apply]; ring
  have hcol_mem : ∀ j : Fin r, (fun row ↦ W_r row j) ∈ LinearMap.range M.mulVecLin := fun j ↦
    ⟨(ev (e j).1)⁻¹ • (fun row ↦ W_r row j), by
      ext row; simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [show (M *ᵥ fun r' ↦ W_r r' j) row = (M * W_r) row j from rfl, hMW,
        inv_mul_cancel_left₀ (e j).2.ne']⟩
  have hWMW : W_rᵀ * M * W_r = 1 := by
    rw [hM_eq, show W_rᵀ * (U * Matrix.diagonal ev * Uᵀ) * W_r =
      (Uᵀ * W_r)ᵀ * (Matrix.diagonal ev * (Uᵀ * W_r)) by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]]
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, hUtW, hDiagUtW, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; have hpos := (e a).2; have hne := (Real.sqrt_pos.mpr hpos).ne'
      simp only [↓reduceIte]; field_simp; exact (Real.sq_sqrt hpos.le).symm
    · rw [ite_eq_right fun h' ↦ hab (e.injective (Subtype.ext h')), mul_zero, ite_eq_right hab]
  refine ⟨r, W_r, ⟨hcol_mem, hWMW⟩, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, show W_r *ᵥ x = ∑ j : Fin r, x j • (fun row ↦ W_r row j) by
      ext row; simp [Matrix.mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hcol_mem j)
  · rintro _ ⟨v, rfl⟩; rw [Matrix.mulVecLin_apply, hM_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    let y := (Matrix.diagonal ev * Uᵀ) *ᵥ v
    refine ⟨fun j ↦ Real.sqrt (ev (e j).1) * y (e j).1, ?_⟩
    ext row; rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    change _ = ∑ i : Fin n, U row i * y i
    have hsum_e : ∑ j : Fin r, W_r row j * (Real.sqrt (ev (e j).1) * y (e j).1) =
        ∑ p : PosIdx, U row p.1 * y p.1 := Fintype.sum_equiv e _ _ fun j ↦ by
      have hne : Real.sqrt (ev (e j).1) ≠ 0 := (Real.sqrt_pos.mpr (e j).2).ne'
      dsimp [W_r]; field_simp
    have hsum_sub : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < ev i), U row i * y i =
        ∑ p : PosIdx, U row p.1 * y p.1 := Finset.sum_subtype _ (fun _ ↦ by simp) _
    rw [hsum_e, ← hsum_sub]; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    rw [show y i = 0 by dsimp [y]; rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
      le_antisymm hi (hM.eigenvalues_nonneg i), zero_mul], mul_zero]

private lemma exists_gOrthonormal_basis {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    ∃ Z : Matrix (Fin m) (Fin m) ℝ, Zᵀ * G * Z = 1 := by
  let hH := hG.isHermitian; let ev := hH.eigenvalues
  let U : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let Dinv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (ev i))⁻¹
  refine ⟨U * Dinv, ?_⟩
  have hspec : Uᵀ * G * U = Matrix.diagonal ev := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose,
    show Dinv * Uᵀ * G * (U * Dinv) = Dinv * (Uᵀ * G * U) * Dinv by simp only [Matrix.mul_assoc],
    hspec]
  ext i j; simp only [Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; have hpos := hG.eigenvalues_pos i
    have hne : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp; exact (Real.sq_sqrt hpos.le).symm
  · simp

private lemma dot_self_eq_one_of_mNorm_one {k : ℕ} {c : ℝ} {x : Fin k → ℝ} (hc : c ≠ 0)
    (hm : mNorm 1 x = c) : dotProduct (c⁻¹ • x) (c⁻¹ • x) = 1 := by
  have hnn : 0 ≤ dotProduct x x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hdot : dotProduct x x = c ^ 2 := by
    rw [← hm, mNorm_def, mInner_def, Matrix.one_mulVec, Real.sq_sqrt hnn]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot]; field_simp

private lemma standard_ggkbU_dot_self {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℝ) (b : Fin m → ℝ)
    (i : ℕ) (hβ : ggkbBeta C 1 1 b i ≠ 0) :
    dotProduct (ggkbU C 1 1 b i) (ggkbU C 1 1 b i) = 1 := by
  rcases i with _ | k
  · rw [ggkbU_zero, ← ggkbBeta_zero C 1 1 b, ite_eq_right_iff.mpr fun h ↦ absurd h hβ]
    exact dot_self_eq_one_of_mNorm_one hβ (ggkbBeta_zero C 1 1 b)
  · rw [ggkbU_succ]; dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ]
    exact dot_self_eq_one_of_mNorm_one hβ (ggkbBeta_succ C 1 1 b k)

private lemma standard_ggkbV_dot_self {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℝ) (b : Fin m → ℝ)
    (i : ℕ) (hα : ggkbAlpha C 1 1 b i ≠ 0) :
    dotProduct (ggkbV C 1 1 b i) (ggkbV C 1 1 b i) = 1 := by
  rcases i with _ | k
  · rw [ggkbV_zero]; dsimp only
    rw [← ggkbAlpha_zero C 1 1 b, ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    exact dot_self_eq_one_of_mNorm_one hα (ggkbAlpha_zero C 1 1 b)
  · rw [ggkbV_succ]; dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    exact dot_self_eq_one_of_mNorm_one hα (ggkbAlpha_succ C 1 1 b k)

private lemma standard_ggkb_eq_lanczos {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℝ) (b : Fin m → ℝ) :
    let H : Matrix (Fin m) (Fin m) ℝ := C * Cᵀ
    let bEu : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 b
    ∀ i : ℕ,
      (∀ j < i, ggkbAlpha C 1 1 b j ≠ 0 ∧ ggkbBeta C 1 1 b j ≠ 0) →
      (ggkbBeta C 1 1 b i ≠ 0 →
        ggkbU C 1 1 b i = (Matrix.lanczosVec H bEu i).ofLp ∧
        (ggkbAlpha C 1 1 b i ≠ 0 →
          dotProduct (ggkbU C 1 1 b i) (ggkbU C 1 1 b (i + 1)) = 0 ∧
          Matrix.lanczosDiag H bEu i =
            (if i = 0 then 0 else ggkbBeta C 1 1 b i ^ 2) + ggkbAlpha C 1 1 b i ^ 2 ∧
          Matrix.lanczosRes H bEu i =
            (ggkbAlpha C 1 1 b i * ggkbBeta C 1 1 b (i + 1)) •
              WithLp.toLp 2 (ggkbU C 1 1 b (i + 1)) ∧
          Matrix.lanczosSubdiag H bEu i =
            ggkbAlpha C 1 1 b i * ggkbBeta C 1 1 b (i + 1))) := by
  intro H bEu
  have hstep1 := (ggkb_step_relations Matrix.PosSemidef.one Matrix.PosDef.one b (A := C)).2
  have hinner_ofLp : ∀ x y : EuclideanSpace ℝ (Fin m), inner ℝ x y = dotProduct x.ofLp y.ofLp :=
    fun x y ↦ by rw [PiLp.inner_apply, dotProduct]; simp [RCLike.inner_apply, mul_comm]
  have hH_apply : ∀ x : EuclideanSpace ℝ (Fin m), (H.toEuclideanLin x).ofLp = C *ᵥ (Cᵀ *ᵥ x.ofLp) :=
    fun x ↦ by simp [H, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hsub_calc : ∀ {k : ℕ},
      Matrix.lanczosRes H bEu k = (ggkbAlpha C 1 1 b k * ggkbBeta C 1 1 b (k + 1)) •
          WithLp.toLp 2 (ggkbU C 1 1 b (k + 1)) →
      Matrix.lanczosSubdiag H bEu k = ggkbAlpha C 1 1 b k * ggkbBeta C 1 1 b (k + 1) := by
    intro k hres
    have hα_nn : 0 ≤ ggkbAlpha C 1 1 b k := by
      cases k <;> [rw [ggkbAlpha_zero]; rw [ggkbAlpha_succ]] <;> exact mNorm_nonneg _ _
    have hβ_nn : 0 ≤ ggkbBeta C 1 1 b (k + 1) := by rw [ggkbBeta_succ]; exact mNorm_nonneg _ _
    rw [Matrix.lanczosSubdiag_def, hres, norm_smul, Real.norm_of_nonneg (mul_nonneg hα_nn hβ_nn)]
    by_cases hβ1 : ggkbBeta C 1 1 b (k + 1) = 0; · simp only [hβ1, mul_zero, zero_mul]
    rw [EuclideanSpace.norm_eq, show ∑ j : Fin m, ‖ggkbU C 1 1 b (k + 1) j‖ ^ 2 = 1 by
      simpa [dotProduct, sq] using standard_ggkbU_dot_self C b (k + 1) hβ1, Real.sqrt_one, mul_one]
  intro i; induction i with
  | zero =>
    intro _ hβ0
    have hnorm_b : ‖bEu‖ = ggkbBeta C 1 1 b 0 := by
      rw [ggkbBeta_zero, mNorm_def, mInner_def, Matrix.one_mulVec, EuclideanSpace.norm_eq]
      congr 1; simp [bEu, dotProduct, sq]
    have hu0 : ggkbU C 1 1 b 0 = (Matrix.lanczosVec H bEu 0).ofLp := by
      rw [ggkbU_zero, ← ggkbBeta_zero C 1 1 b, ite_eq_right_iff.mpr fun h ↦ absurd h hβ0,
        Matrix.lanczosVec_zero, hnorm_b]; rfl
    refine ⟨hu0, fun hα0 ↦ ?_⟩
    have hu0_norm := standard_ggkbU_dot_self C b 0 hβ0
    have hv0_norm := standard_ggkbV_dot_self C b 0 hα0
    have hAtu0 := (hstep1 0).2
    simp only [↓reduceIte, zero_add, Matrix.pinv_one, Matrix.one_mulVec] at hAtu0
    have hu01 : dotProduct (ggkbU C 1 1 b 0) (ggkbU C 1 1 b 1) = 0 := by
      rw [ggkbU_succ]; dsimp only
      split_ifs <;> [simp; rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hu0_norm, mul_one, ← Matrix.dotProduct_transpose_mulVec C, hAtu0,
        dotProduct_smul, smul_eq_mul, hv0_norm, mul_one, sub_self, mul_zero]]
    have hdiag0 : Matrix.lanczosDiag H bEu 0 =
        (if (0 : ℕ) = 0 then 0 else ggkbBeta C 1 1 b 0 ^ 2) + ggkbAlpha C 1 1 b 0 ^ 2 := by
      simp only [↓reduceIte, zero_add, Matrix.lanczosDiag_zero, hinner_ofLp, ← hu0, hH_apply,
        ← Matrix.dotProduct_transpose_mulVec C, hAtu0, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hv0_norm, mul_one, sq]
    have hres0 : Matrix.lanczosRes H bEu 0 =
        (ggkbAlpha C 1 1 b 0 * ggkbBeta C 1 1 b 1) • WithLp.toLp 2 (ggkbU C 1 1 b 1) := by
      apply WithLp.ofLp_injective 2
      rw [Matrix.lanczosRes_zero, WithLp.ofLp_sub, WithLp.ofLp_smul, hH_apply, ← hu0, hdiag0,
        hAtu0, Matrix.mulVec_smul, (hstep1 0).1]
      simp only [↓reduceIte, zero_add, WithLp.ofLp_smul, smul_add, smul_smul, ← sq,
        add_sub_cancel_left]
    exact ⟨hu01, hdiag0, hres0, hsub_calc hres0⟩
  | succ k ih =>
    intro hnb hβk1; obtain ⟨hαk, hβk⟩ := hnb k (Nat.lt_succ_self k)
    obtain ⟨huk, hspec_k⟩ := ih (fun j hj ↦ hnb j (by omega)) hβk
    obtain ⟨hu_orth_k, _, hres_k, hsub_k⟩ := hspec_k hαk
    have huk1 : ggkbU C 1 1 b (k + 1) = (Matrix.lanczosVec H bEu (k + 1)).ofLp := by
      rw [Matrix.lanczosVec_succ, hres_k, WithLp.ofLp_smul, WithLp.ofLp_smul, smul_smul, ← hsub_k]
      change ggkbU C 1 1 b (k + 1) =
        ((H.lanczosSubdiag bEu k)⁻¹ * H.lanczosSubdiag bEu k) • ggkbU C 1 1 b (k + 1)
      rw [inv_mul_cancel₀ (hsub_k ▸ mul_ne_zero hαk hβk1), one_smul]
    refine ⟨huk1, fun hαk1 ↦ ?_⟩
    have huk1_norm := standard_ggkbU_dot_self C b (k + 1) hβk1
    have hvk_norm := standard_ggkbV_dot_self C b k hαk
    have hvk1_norm := standard_ggkbV_dot_self C b (k + 1) hαk1
    have hAtuk1 := (hstep1 (k + 1)).2
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Matrix.pinv_one,
      Matrix.one_mulVec] at hAtuk1
    have hv_orth : dotProduct (ggkbV C 1 1 b k) (ggkbV C 1 1 b (k + 1)) = 0 := by
      have h1 : dotProduct (ggkbV C 1 1 b k) (Cᵀ *ᵥ ggkbU C 1 1 b (k + 1)) =
          ggkbBeta C 1 1 b (k + 1) := by
        rw [Matrix.dotProduct_transpose_mulVec C, (hstep1 k).1, dotProduct_add, dotProduct_smul,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm _ (ggkbU C 1 1 b k),
          hu_orth_k, huk1_norm, mul_zero, mul_one, zero_add]
      have h2 := congrArg (dotProduct (ggkbV C 1 1 b k)) hAtuk1
      rw [h1, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hvk_norm, mul_one] at h2
      exact (mul_eq_zero.mp (by linarith)).resolve_left hαk1
    have huk12 : dotProduct (ggkbU C 1 1 b (k + 1)) (ggkbU C 1 1 b (k + 2)) = 0 := by
      conv_lhs => rhs; rw [ggkbU_succ]
      dsimp only; split_ifs <;> [simp; rw [dotProduct_smul, smul_eq_mul, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, huk1_norm, mul_one, ← Matrix.dotProduct_transpose_mulVec C,
        hAtuk1, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm _ (ggkbV C 1 1 b k), hv_orth, hvk1_norm, mul_zero, mul_one, zero_add,
        sub_self, mul_zero]]
    have hdiagk1 : Matrix.lanczosDiag H bEu (k + 1) =
        (if k + 1 = 0 then 0 else ggkbBeta C 1 1 b (k + 1) ^ 2) +
          ggkbAlpha C 1 1 b (k + 1) ^ 2 := by
      simp only [Nat.succ_ne_zero, ↓reduceIte, Matrix.lanczosDiag_succ, hinner_ofLp,
        WithLp.ofLp_sub, WithLp.ofLp_smul, ← huk, ← huk1, hH_apply, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hsub_k, dotProduct_comm (ggkbU C 1 1 b (k + 1)) (ggkbU C 1 1 b k), hu_orth_k,
        mul_zero, sub_zero, ← Matrix.dotProduct_transpose_mulVec C, hAtuk1, dotProduct_add,
        add_dotProduct, smul_dotProduct, hvk_norm, hvk1_norm, hv_orth,
        dotProduct_comm _ (ggkbV C 1 1 b k)]; ring
    have hresk1 : Matrix.lanczosRes H bEu (k + 1) =
        (ggkbAlpha C 1 1 b (k + 1) * ggkbBeta C 1 1 b (k + 2)) •
          WithLp.toLp 2 (ggkbU C 1 1 b (k + 2)) := by
      apply WithLp.ofLp_injective 2
      rw [Matrix.lanczosRes_succ, show (RCLike.ofReal (Matrix.lanczosSubdiag H bEu k) : ℝ) =
          Matrix.lanczosSubdiag H bEu k from rfl, WithLp.ofLp_sub, WithLp.ofLp_sub,
        WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_smul, hH_apply, ← huk, ← huk1, hsub_k,
        hdiagk1, hAtuk1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, (hstep1 k).1,
        (hstep1 (k + 1)).1]
      ext row; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.succ_ne_zero,
        ↓reduceIte, sq, Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl]; ring
    exact ⟨huk12, hdiagk1, hresk1, hsub_calc hresk1⟩

private lemma map_krylovSubspace_of_intertwine {m n k : ℕ}
    (T : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (v : Fin n → ℝ) (hTA : B * T = T * A) :
    (Module.End.krylovSubspace A.mulVecLin v k).map T.mulVecLin =
      Module.End.krylovSubspace B.mulVecLin (T *ᵥ v) k := by
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span,
    ← Set.image_comp]; congr 1; ext x; simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
  have hpow : ∀ j : ℕ, T.mulVecLin ((A.mulVecLin ^ j) v) = (B.mulVecLin ^ j) (T *ᵥ v) := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; simp [hTA]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, (hpow j).symm.trans hx⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, (hpow j).trans hx⟩⟩

private lemma range_mulVecLin_eq_span_cols {p k : ℕ} (M' : Matrix (Fin p) (Fin k) ℝ) :
    LinearMap.range M'.mulVecLin =
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fun row ↦ M' row j) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ ⟨Pi.single j 1, by
    rw [← hj]; ext row; simp⟩)
  rintro _ ⟨x, rfl⟩; rw [Matrix.mulVecLin_apply, show M' *ᵥ x = ∑ j : Fin k, x j •
    (fun row ↦ M' row j) by ext row; simp [Matrix.mulVec, dotProduct, mul_comm]]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma span_cols_left_mul {m n k : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    Submodule.span ℝ (Set.range fun j : Fin k ↦ fun row ↦ (T * X) row j) =
      (Submodule.span ℝ (Set.range fun j : Fin k ↦ fun row ↦ X row j)).map T.mulVecLin := by
  rw [show (fun j : Fin k ↦ fun row ↦ (T * X) row j) =
      T.mulVecLin ∘ fun j : Fin k ↦ fun row ↦ X row j by
    ext j row; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct], Set.range_comp,
    Submodule.map_span]

private lemma span_cols_mul_right_of_isUnit {m k : ℕ} (Y : Matrix (Fin m) (Fin k) ℝ)
    {R : Matrix (Fin k) (Fin k) ℝ} (hR : IsUnit R) :
    Submodule.span ℝ (Set.range fun j : Fin k ↦ fun row ↦ (Y * R) row j) =
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fun row ↦ Y row j) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  rw [← range_mulVecLin_eq_span_cols, ← range_mulVecLin_eq_span_cols]
  exact le_antisymm (fun _ ⟨x, hx⟩ ↦ ⟨R *ᵥ x, by simpa [Matrix.mulVec_mulVec] using hx⟩)
    (fun _ ⟨x, hx⟩ ↦ ⟨R⁻¹ *ᵥ x, by simpa [Matrix.mulVec_mulVec, R.mul_nonsing_inv hdet] using hx⟩)

private lemma standard_ggkb_orthonormal_and_krylov {m r k : ℕ}
    (C : Matrix (Fin m) (Fin r) ℝ) (b : Fin m → ℝ)
    (hnb : ∀ i < k, ggkbAlpha C 1 1 b i ≠ 0 ∧ ggkbBeta C 1 1 b i ≠ 0) :
    (ggkbVMat C 1 1 b k)ᵀ * ggkbVMat C 1 1 b k = 1 ∧
      (ggkbUMat C 1 1 b k)ᵀ * ggkbUMat C 1 1 b k = 1 ∧
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fun row ↦ ggkbVMat C 1 1 b k row j) =
        Module.End.krylovSubspace (Cᵀ * C).mulVecLin (Cᵀ *ᵥ b) k ∧
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fun row ↦ ggkbUMat C 1 1 b k row j) =
        Module.End.krylovSubspace (C * Cᵀ).mulVecLin b k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨by ext i; exact i.elim0, by ext i; exact i.elim0,
      by simp [Set.range_eq_empty], by simp [Set.range_eq_empty]⟩
  · let H : Matrix (Fin m) (Fin m) ℝ := C * Cᵀ
    let bEu : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 b
    have hH_herm : H.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    have hbEu_ne : bEu ≠ 0 := fun hb0 ↦ (hnb 0 hk).2 (by
      rw [show b = 0 from congrArg WithLp.ofLp hb0, ggkbBeta_zero, mNorm_zero])
    have hsub_ne : ∀ j : ℕ, j + 1 < k → Matrix.lanczosSubdiag H bEu j ≠ 0 := fun j hj ↦ by
      obtain ⟨hαj, hβj⟩ := hnb j (by omega)
      rw [((standard_ggkb_eq_lanczos C b j (fun s hs ↦ hnb s (by omega)) hβj).2 hαj).2.2.2]
      exact mul_ne_zero hαj (hnb (j + 1) hj).2
    have hdim : Module.finrank ℝ (Module.End.krylovSubspace H.toEuclideanLin bEu k) = k :=
      (Matrix.finrank_krylovSubspace_eq_iff_lanczosSubdiag_ne_zero hH_herm hk).mpr
        ⟨hbEu_ne, hsub_ne⟩
    have hU_eq_Q : ggkbUMat C 1 1 b k = Matrix.lanczosQ H bEu k := by
      ext row j; rw [ggkbUMat_apply, Matrix.lanczosQ_apply,
        (standard_ggkb_eq_lanczos C b j.1 (fun s hs ↦ hnb s (by omega)) (hnb j.1 j.2).2).1]
    have hY_orth : (ggkbUMat C 1 1 b k)ᵀ * ggkbUMat C 1 1 b k = 1 := by
      rw [hU_eq_Q]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.conjTranspose_lanczosQ_mul_self hH_herm hdim
    have hY_span : Submodule.span ℝ (Set.range fun j : Fin k ↦ fun row ↦ ggkbUMat C 1 1 b k row j) =
        Module.End.krylovSubspace H.mulVecLin b k := by
      rw [hU_eq_Q]; exact Matrix.span_col_lanczosQ_eq_krylovSubspace hH_herm hdim
    let α : Fin k → ℝ := fun j ↦ ggkbAlpha C 1 1 b j.1
    let β : Fin (k - 1) → ℝ := fun j ↦ ggkbBeta C 1 1 b (j.1 + 1)
    let L : Matrix (Fin k) (Fin k) ℝ := Matrix.lowerBidiag α β
    have hL_unit : IsUnit L := Matrix.isUnit_lowerBidiag_iff.mpr fun j ↦ (hnb j.1 j.2).1.isUnit
    have hdetL := (Matrix.isUnit_iff_isUnit_det L).mp hL_unit
    have hdetLt : IsUnit Lᵀ.det := by rwa [Matrix.det_transpose]
    have hCtY : Cᵀ * ggkbUMat C 1 1 b k = ggkbVMat C 1 1 b k * Lᵀ := by
      ext row col
      have hcol := congrFun
        ((ggkb_step_relations Matrix.PosSemidef.one Matrix.PosDef.one b (A := C)).2 col.1).2 row
      rw [Matrix.pinv_one, Matrix.one_mulVec, Matrix.one_mulVec] at hcol
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcol
      change ∑ j : Fin m, Cᵀ row j * ggkbUMat C 1 1 b k j col = _
      simp_rw [ggkbUMat_apply]; rw [hcol]; dsimp [L]; rw [mul_lowerBidiag_transpose_apply]
      by_cases hc0 : col.1 = 0; · simp [hc0, α, mul_comm]
      have hc_pos : 0 < col.1 := Nat.pos_of_ne_zero hc0
      simp only [hc0, ↓reduceIte, hc_pos, ↓reduceDIte, ggkbVMat_apply, α, β,
        Pi.smul_apply, smul_eq_mul, Nat.sub_add_cancel hc_pos]; ring
    have hLLt : L * Lᵀ = Matrix.lanczosT H bEu k := by
      have hlanc := fun (j : Fin k) ↦ ((standard_ggkb_eq_lanczos C b j.1
        (fun s hs ↦ hnb s (by omega)) (hnb j.1 j.2).2).2 (hnb j.1 j.2).1)
      ext i j; dsimp [L]; rw [mul_lowerBidiag_transpose_apply]; by_cases hij : i.1 = j.1
      · cases Fin.ext hij; rw [Matrix.lanczosT_apply_diag, Matrix.lowerBidiag_apply_self,
          (hlanc i).2.1]; by_cases hi0 : i.1 = 0; · simp [hi0, α, sq]
        have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        simp only [hi0, ↓reduceIte, hi_pos, ↓reduceDIte]
        rw [Matrix.lowerBidiag_apply_of_eq_add_one _ _ (by dsimp; omega)]
        simp only [α, β, Nat.sub_add_cancel hi_pos, sq]; ring
      · by_cases hsub : i.1 = j.1 + 1
        · rw [Matrix.lanczosT_apply_subdiag _ _ hsub,
            Matrix.lowerBidiag_apply_of_eq_add_one _ _ hsub, (hlanc j).2.2.2]
          by_cases hj0 : 0 < j.1
          · simp only [hj0, ↓reduceDIte]; rw [Matrix.lowerBidiag_apply_ne _ _
              ⟨by dsimp; omega, by dsimp; omega⟩, zero_mul, add_zero]; simp [α, β, mul_comm]
          · simp [hj0, α, β, mul_comm]
        · by_cases hsup : i.1 + 1 = j.1
          · have hj_pos : 0 < j.1 := by omega
            rw [Matrix.lanczosT_apply_superdiag _ _ hsup,
              Matrix.lowerBidiag_apply_ne _ _ ⟨hij, hsub⟩, zero_mul, zero_add]
            simp only [hj_pos, ↓reduceDIte]
            rw [show (⟨j.1 - 1, by omega⟩ : Fin k) = i from Fin.ext (by dsimp; omega),
              Matrix.lowerBidiag_apply_self, show (⟨j.1 - 1, by omega⟩ : Fin (k - 1)) =
              ⟨i.1, by omega⟩ from Fin.ext (by dsimp; omega), (hlanc i).2.2.2]; simp [α, β]
          · rw [Matrix.lanczosT_apply_of_off_tridiag _ _ (by omega),
              Matrix.lowerBidiag_apply_ne _ _ ⟨hij, hsub⟩, zero_mul, zero_add]
            split_ifs with hj0
            · rw [Matrix.lowerBidiag_apply_ne _ _ ⟨by dsimp; omega, by dsimp; omega⟩, zero_mul]
            · rfl
    have hX_orth : (ggkbVMat C 1 1 b k)ᵀ * ggkbVMat C 1 1 b k = 1 := by
      have hprod : L * ((ggkbVMat C 1 1 b k)ᵀ * ggkbVMat C 1 1 b k) * Lᵀ = L * Lᵀ := calc
        L * ((ggkbVMat C 1 1 b k)ᵀ * ggkbVMat C 1 1 b k) * Lᵀ
            = (ggkbVMat C 1 1 b k * Lᵀ)ᵀ * (ggkbVMat C 1 1 b k * Lᵀ) := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = (ggkbUMat C 1 1 b k)ᵀ * H * ggkbUMat C 1 1 b k := by
              rw [← hCtY]; simp only [H, Matrix.transpose_mul, Matrix.transpose_transpose,
                Matrix.mul_assoc]
        _ = L * Lᵀ := by
              rw [hU_eq_Q, hLLt]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
                Matrix.conjTranspose_lanczosQ_mul_mul hH_herm hdim
      calc (ggkbVMat C 1 1 b k)ᵀ * ggkbVMat C 1 1 b k
          = L⁻¹ * (L * ((ggkbVMat C 1 1 b k)ᵀ * ggkbVMat C 1 1 b k) * Lᵀ) * (Lᵀ)⁻¹ := by
            simp only [← Matrix.mul_assoc, L.nonsing_inv_mul hdetL, Matrix.one_mul]
            simp only [Matrix.mul_assoc, Lᵀ.mul_nonsing_inv hdetLt, Matrix.mul_one]
        _ = L⁻¹ * (L * Lᵀ) * (Lᵀ)⁻¹ := by rw [hprod]
        _ = 1 := by simp only [← Matrix.mul_assoc, L.nonsing_inv_mul hdetL, Matrix.one_mul,
            Lᵀ.mul_nonsing_inv hdetLt]
    have hX_span : Submodule.span ℝ (Set.range fun j : Fin k ↦ fun row ↦ ggkbVMat C 1 1 b k row j) =
        Module.End.krylovSubspace (Cᵀ * C).mulVecLin (Cᵀ *ᵥ b) k := by
      have hLt_inv_unit : IsUnit (Lᵀ)⁻¹ := (Matrix.isUnit_iff_isUnit_det _).mpr (by
        rw [Matrix.det_nonsing_inv]; exact hdetLt.ringInverse)
      rw [show ggkbVMat C 1 1 b k = Cᵀ * (ggkbUMat C 1 1 b k * (Lᵀ)⁻¹) by
          rw [← Matrix.mul_assoc, hCtY, Matrix.mul_assoc, Lᵀ.mul_nonsing_inv hdetLt,
            Matrix.mul_one],
        span_cols_left_mul, span_cols_mul_right_of_isUnit _ hLt_inv_unit, hY_span]
      exact map_krylovSubspace_of_intertwine Cᵀ H (Cᵀ * C) b (by simp [H, Matrix.mul_assoc])
    exact ⟨hX_orth, hY_orth, hX_span, hY_span⟩

/-- **Proposition 4.1 (`\label{prop:gGKB1}`)**: for `M.PosSemidef`, `G.PosDef`, and non-breakdown
`∀ i < k, ggkbAlpha A M G b i ≠ 0 ∧ ggkbBeta A M G b i ≠ 0`:
1. `(ggkbVMat A M G b k)ᵀ * M * ggkbVMat A M G b k = 1` (`M`-orthonormality of $\{v_1,\dots,v_k\}$),
2. `(ggkbUMat A M G b k)ᵀ * G * ggkbUMat A M G b k = 1` (`G`-orthonormality of $\{u_1,\dots,u_k\}$),
3. the span of columns of `ggkbVMat A M G b k` equals
   `Module.End.krylovSubspace (M.pinv * Aᵀ * G * A).mulVecLin (M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ b))) k`, and
4. the span of columns of `ggkbUMat A M G b k` equals
   `Module.End.krylovSubspace (A * M.pinv * Aᵀ * G).mulVecLin b k`. -/
theorem ggkb_orthonormal_and_krylov {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (b : Fin m → ℝ)
    (hnb : ∀ i < k, ggkbAlpha A M G b i ≠ 0 ∧ ggkbBeta A M G b i ≠ 0) :
    (ggkbVMat A M G b k)ᵀ * M * ggkbVMat A M G b k = 1 ∧
      (ggkbUMat A M G b k)ᵀ * G * ggkbUMat A M G b k = 1 ∧
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fun row ↦ ggkbVMat A M G b k row j) =
        Module.End.krylovSubspace (M.pinv * Aᵀ * G * A).mulVecLin
          (M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ b))) k ∧
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fun row ↦ ggkbUMat A M G b k row j) =
        Module.End.krylovSubspace (A * M.pinv * Aᵀ * G).mulVecLin b k := by
  obtain ⟨r, W_r, hW, hrange⟩ := exists_mOrthonormal_basis hM
  obtain ⟨Z, hZ⟩ := exists_gOrthonormal_basis hG
  let C : Matrix (Fin m) (Fin r) ℝ := Zᵀ * G * A * W_r
  let bbar : Fin m → ℝ := Zᵀ *ᵥ (G *ᵥ b)
  have hcoord := ggkb_coord_equiv (A := A) hM.isHermitian.isSymm hG hW hrange hZ b
  have hnbC : ∀ i < k, ggkbAlpha C 1 1 bbar i ≠ 0 ∧ ggkbBeta C 1 1 bbar i ≠ 0 := fun i hi ↦ by
    obtain ⟨hβi, _, hαi, _⟩ := hcoord i; exact ⟨hαi ▸ (hnb i hi).1, hβi ▸ (hnb i hi).2⟩
  obtain ⟨hX_orth, hY_orth, hX_span, hY_span⟩ := standard_ggkb_orthonormal_and_krylov C bbar hnbC
  have hV_eq : ggkbVMat A M G b k = W_r * ggkbVMat C 1 1 bbar k := by
    ext row j; rw [ggkbVMat_apply, (hcoord j.1).2.2.2, Matrix.mul_apply]; rfl
  have hU_eq : ggkbUMat A M G b k = Z * ggkbUMat C 1 1 bbar k := by
    ext row j; rw [ggkbUMat_apply, (hcoord j.1).2.1, Matrix.mul_apply]; rfl
  have hZZtG : Z * Zᵀ * G = 1 := right_inv_of_transpose_mul_mul_eq_one hZ
  have hMpinv : M.pinv = W_r * W_rᵀ :=
    pinv_eq_mul_transpose_of_range hM.isHermitian.isSymm hW hrange
  have hCt : Cᵀ = W_rᵀ * Aᵀ * G * Z := by
    simp [C, Matrix.transpose_mul, hG.isHermitian.isSymm.eq, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hV_eq, Matrix.transpose_mul, show (ggkbVMat C 1 1 bbar k)ᵀ * W_rᵀ * M *
      (W_r * ggkbVMat C 1 1 bbar k) = (ggkbVMat C 1 1 bbar k)ᵀ *
        ((W_rᵀ * M * W_r) * ggkbVMat C 1 1 bbar k) by simp only [Matrix.mul_assoc],
      hW.2, Matrix.one_mul, hX_orth]
  · rw [hU_eq, Matrix.transpose_mul, show (ggkbUMat C 1 1 bbar k)ᵀ * Zᵀ * G *
      (Z * ggkbUMat C 1 1 bbar k) = (ggkbUMat C 1 1 bbar k)ᵀ *
        ((Zᵀ * G * Z) * ggkbUMat C 1 1 bbar k) by simp only [Matrix.mul_assoc],
      hZ, Matrix.one_mul, hY_orth]
  · have hW_intertwine : (M.pinv * Aᵀ * G * A) * W_r = W_r * (Cᵀ * C) := by
      rw [hMpinv, show (W_r * W_rᵀ * Aᵀ * G * A) * W_r =
        (W_r * W_rᵀ) * Aᵀ * G * (Z * Zᵀ * G) * A * W_r by rw [hZZtG, Matrix.mul_one], hCt]
      simp only [C, Matrix.mul_assoc]
    have hW_init : W_r *ᵥ (Cᵀ *ᵥ bbar) = M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ b)) := by
      rw [hCt, show W_r *ᵥ ((W_rᵀ * Aᵀ * G * Z) *ᵥ bbar) =
        ((W_r * W_rᵀ) * Aᵀ * G * (Z * Zᵀ * G)) *ᵥ b by
        simp only [bbar, Matrix.mulVec_mulVec, Matrix.mul_assoc], hZZtG, Matrix.mul_one, ← hMpinv]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hV_eq, span_cols_left_mul, hX_span, map_krylovSubspace_of_intertwine W_r (Cᵀ * C)
      (M.pinv * Aᵀ * G * A) (Cᵀ *ᵥ bbar) hW_intertwine, hW_init]
  · have hZ_intertwine : (A * M.pinv * Aᵀ * G) * Z = Z * (C * Cᵀ) := by
      rw [show (A * M.pinv * Aᵀ * G) * Z = (Z * Zᵀ * G) * A * (W_r * W_rᵀ) * Aᵀ * G * Z by
        rw [hZZtG, Matrix.one_mul, ← hMpinv], hCt]; simp only [C, Matrix.mul_assoc]
    have hZ_init : Z *ᵥ bbar = b := by
      simp only [bbar, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hZZtG, Matrix.one_mulVec]
    rw [hU_eq, span_cols_left_mul, hY_span, map_krylovSubspace_of_intertwine Z (C * Cᵀ)
      (A * M.pinv * Aᵀ * G) bbar hZ_intertwine, hZ_init]

/-! ### 4. Lemma 4.1: Vector Degree and Active GSVD Eigenspace Count (`\label{lem:deg}`) -/

private lemma krylovSubmodule_eq_krylovSubspace_of_succ_eq {n m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (hsucc : Module.End.krylovSubspace C.mulVecLin v (m + 1) =
      Module.End.krylovSubspace C.mulVecLin v m) :
    Module.End.krylovSubmodule C.mulVecLin v = Module.End.krylovSubspace C.mulVecLin v m := by
  rw [← Module.End.iSup_krylovSubspace_eq_krylovSubmodule]
  refine le_antisymm (iSup_le fun N ↦ ?_) (le_iSup _ m)
  rcases le_or_gt m N with hle | hlt
  · exact (Module.End.krylovSubspace_eq_of_succ_eq hsucc hle).le
  · exact Module.End.krylovSubspace_mono C.mulVecLin v hlt.le

/-- The degree $\mathrm{deg}_C(v)$ of a vector $v \in \mathbb{R}^n$ with respect to a square matrix
$C \in \mathbb{R}^{n \times n}$, defined as the dimension of the cyclic Krylov submodule
$K_C(v) = \mathrm{span}\{C^j v \mid j \ge 0\}$ (`Lemma 4.1`, `\label{lem:deg}`). -/
@[expose] noncomputable def vectorDegree {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : ℕ :=
  Module.finrank ℝ (Module.End.krylovSubmodule C.mulVecLin v)

/-- Definitional expansion of `vectorDegree`. -/
theorem vectorDegree_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    vectorDegree C v = Module.finrank ℝ (Module.End.krylovSubmodule C.mulVecLin v) := rfl

private lemma pow_mulVec_eq_pow_mulVecLin {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (j : ℕ) : (C ^ j) *ᵥ v = (C.mulVecLin ^ j) v := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, pow_succ', mul_apply_eq_comp]; rfl

/-- Minimal annihilating polynomial degree characterization of `vectorDegree` (`Lemma 4.1`,
corrected Eq. (4.7) requiring $p \neq 0$). -/
theorem vectorDegree_eq_sInf {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    vectorDegree C v =
      sInf {k : ℕ | ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ k ∧ (Polynomial.aeval C p) *ᵥ v = 0} := by
  let S := {k : ℕ | ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ k ∧ (Polynomial.aeval C p) *ᵥ v = 0}
  let d := vectorDegree C v
  have hd_mem : d ∈ S := by
    let ψ : (Fin (d + 1) → ℝ) →ₗ[ℝ] Module.End.krylovSubmodule C.mulVecLin v :=
      { toFun := fun c ↦ ⟨∑ i : Fin (d + 1), c i • ((C.mulVecLin ^ i.1) v),
          Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Module.End.pow_apply_mem_krylovSubmodule _ v i.1)⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
    have hnot_inj : ¬ Function.Injective ψ := fun hinj ↦ by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_pi, Fintype.card_fin, ← vectorDegree_def, d] at hle; omega
    rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
    obtain ⟨c, hc0, hc_ne⟩ := hnot_inj; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
    let p : ℝ[X] := ∑ i : Fin (d + 1), Polynomial.monomial i.1 (c i)
    have hp_coeff : ∀ j : ℕ, p.coeff j = if hj : j < d + 1 then c ⟨j, hj⟩ else 0 := fun j ↦ by
      dsimp [p]; rw [Polynomial.finsetSum_coeff]; split_ifs with hj
      · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hne ↦ by
          simp [Polynomial.coeff_monomial, show i.1 ≠ j from fun h ↦ hne (Fin.ext h)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      · exact Finset.sum_eq_zero fun i _ ↦ by
          simp [Polynomial.coeff_monomial, show i.1 ≠ j from fun h ↦ hj (h ▸ i.2)]
    refine ⟨p, fun hp0 ↦ hi₀ ?_, Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_, ?_⟩
    · simpa [hp_coeff, i₀.2] using congrArg (fun q : ℝ[X] ↦ q.coeff i₀.1) hp0
    · rw [hp_coeff, dite_eq_right (by omega)]
    · simp only [p, map_sum, Polynomial.aeval_monomial, Matrix.sum_mulVec, Matrix.smul_mulVec,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        pow_mulVec_eq_pow_mulVecLin]; exact congrArg Subtype.val hc0
  refine le_antisymm (le_csInf ⟨d, hd_mem⟩ ?_) (Nat.sInf_le hd_mem)
  rintro k ⟨p, hp_ne, hp_deg, hp_eval⟩; let m := p.natDegree
  have hp_expand : ∑ j ∈ Finset.range (m + 1), p.coeff j • ((C.mulVecLin ^ j) v) = 0 := by
    have hev : (Polynomial.aeval C
        (∑ j ∈ Finset.range (m + 1), Polynomial.monomial j (p.coeff j))) *ᵥ v = 0 := by
      rwa [← p.as_sum_range' (m + 1) (Nat.lt_succ_self m)]
    simpa only [map_sum, Polynomial.aeval_monomial, Matrix.sum_mulVec, Matrix.smul_mulVec,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      pow_mulVec_eq_pow_mulVecLin] using hev
  rw [Finset.sum_range_succ] at hp_expand
  have hpow_m_mem : (C.mulVecLin ^ m) v ∈ Module.End.krylovSubspace C.mulVecLin v m := by
    have hlead : p.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    rw [show (C.mulVecLin ^ m) v =
        -(p.coeff m)⁻¹ • ∑ j ∈ Finset.range m, p.coeff j • ((C.mulVecLin ^ j) v) by
      rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right hp_expand, inv_smul_smul₀ hlead]]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Module.End.pow_apply_mem_krylovSubspace C.mulVecLin v (Finset.mem_range.mp hj)))
  have hsucc_eq : Module.End.krylovSubspace C.mulVecLin v (m + 1) =
      Module.End.krylovSubspace C.mulVecLin v m := by
    refine le_antisymm ?_ (Module.End.krylovSubspace_mono C.mulVecLin v (Nat.le_succ m))
    rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    exacts [Module.End.pow_apply_mem_krylovSubspace C.mulVecLin v hlt, hpow_m_mem]
  have hfin_le : Module.finrank ℝ (Module.End.krylovSubspace C.mulVecLin v m) ≤ m := by
    rw [Module.End.krylovSubspace_def, show ((fun j : ℕ ↦ (C.mulVecLin ^ j) v) '' Set.Iio m) =
        Set.range (fun j : Fin m ↦ (C.mulVecLin ^ j.1) v) from Set.ext fun _ ↦
      ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨j, hx⟩ ↦ ⟨j.1, j.2, hx⟩⟩]
    exact (finrank_range_le_card (R := ℝ) (fun j : Fin m ↦ (C.mulVecLin ^ j.1) v)).trans (by simp)
  exact (vectorDegree_def C v).trans_le
    ((krylovSubmodule_eq_krylovSubspace_of_succ_eq C v hsucc_eq) ▸ hfin_le.trans hp_deg)

/-- The finite set of distinct positive eigenvalues $\lambda = c_i^2 > 0$ of $A M^\dag A^\top$
whose corresponding eigenspace projection $\mathcal{P}_{\mathcal{G}_\lambda} b$ is nonzero. -/
@[expose] noncomputable def activeGSVDEigenvalues {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) (b : Fin m → ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ.filter fun i : Fin m ↦
    i.1 < D.q₁ + D.q₂ ∧ dotProduct (fun r ↦ D.P_A r i) b ≠ 0).image fun i : Fin m ↦
      if hi : i.1 < D.q₁ + D.q₂ then
        (gsvdCos (D.q₁ + D.q₂ + D.q₃) D.q₁ D.q₂ D.cMid
          ⟨i.1, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩) ^ 2
      else 0

/-- Definitional expansion of `activeGSVDEigenvalues`. -/
theorem activeGSVDEigenvalues_def {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) (b : Fin m → ℝ) :
    activeGSVDEigenvalues D b = by
      classical
      exact (Finset.univ.filter fun i : Fin m ↦
        i.1 < D.q₁ + D.q₂ ∧ dotProduct (fun r ↦ D.P_A r i) b ≠ 0).image fun i : Fin m ↦
          if hi : i.1 < D.q₁ + D.q₂ then
            (gsvdCos (D.q₁ + D.q₂ + D.q₃) D.q₁ D.q₂ D.cMid
              ⟨i.1, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩) ^ 2
          else 0 := by
  classical simp only [activeGSVDEigenvalues]

/-- The number $s$ of distinct positive eigenvalues of $A M^\dag A^\top$ whose eigenspace
projection $\mathcal{P}_{\mathcal{G}_\lambda} b$ is nonzero (`Lemma 4.1`, `Theorem 4.1`). -/
@[expose] noncomputable def numNonzeroGSVDProj {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) (b : Fin m → ℝ) : ℕ :=
  (activeGSVDEigenvalues D b).card

/-- Definitional expansion of `numNonzeroGSVDProj`. -/
theorem numNonzeroGSVDProj_def {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) (b : Fin m → ℝ) :
    numNonzeroGSVDProj D b = (activeGSVDEigenvalues D b).card := rfl

private lemma vectorDegree_eq_of_vandermonde_decomp {d s : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) {μ : Fin s → ℝ} (hμ : Function.Injective μ)
    {u : Fin s → (Fin d → ℝ)} (hu : LinearIndependent ℝ u)
    (hv : ∀ j : ℕ, (M.mulVecLin ^ j) v = ∑ a : Fin s, (μ a ^ j) • u a) :
    vectorDegree M v = s := by
  refine le_antisymm ?_ ?_
  · have hsub : Module.End.krylovSubmodule M.mulVecLin v ≤ Submodule.span ℝ (Set.range u) := by
      rw [Module.End.krylovSubmodule_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
      change (M.mulVecLin ^ j) v ∈ _; rw [hv j]
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    exact (Submodule.finrank_mono hsub).trans ((finrank_range_le_card (R := ℝ) u).trans (by simp))
  · let iter : Fin s → (Fin d → ℝ) := fun r ↦ (M.mulVecLin ^ r.1) v
    have hdet : (Matrix.vandermonde μ).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr fun h ↦ (ne_of_lt (Finset.mem_Ioi.mp hj)) (hμ h.symm)
    have hiter_li : LinearIndependent ℝ iter := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hsum : ∑ a : Fin s, (Matrix.vandermonde μ *ᵥ g) a • u a = 0 := by
        have h1 : ∑ a : Fin s, (Matrix.vandermonde μ *ᵥ g) a • u a =
            ∑ r : Fin s, g r • ∑ a : Fin s, (μ a ^ r.1) • u a := by
          simp_rw [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Finset.sum_smul,
            Finset.smul_sum]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
            fun _ _ ↦ by rw [mul_comm, smul_smul]
        rw [h1]; simpa only [← hv] using hg
      have hVg0 : Matrix.vandermonde μ *ᵥ g = 0 :=
        funext fun a ↦ Fintype.linearIndependent_iff.mp hu _ hsum a
      rw [← Matrix.one_mulVec g,
        ← (Matrix.vandermonde μ).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet),
        ← Matrix.mulVec_mulVec, hVg0, Matrix.mulVec_zero]; exact fun _ ↦ rfl
    have hsub : Submodule.span ℝ (Set.range iter) ≤ Module.End.krylovSubmodule M.mulVecLin v :=
      Submodule.span_le.mpr fun _ ⟨r, hr⟩ ↦ hr ▸ Module.End.pow_apply_mem_krylovSubmodule _ v r.1
    rw [← Fintype.card_fin s, ← finrank_span_eq_card hiter_li]; exact Submodule.finrank_mono hsub

private lemma sigmaA_apply_eq_gsvdCos {m r q₁ q₂ : ℕ} (cMid : Fin q₂ → ℝ)
    (i : Fin m) (j : Fin r) :
    sigmaA m r q₁ q₂ cMid i j =
      if i.1 = j.1 ∧ i.1 < q₁ + q₂ then gsvdCos r q₁ q₂ cMid j else 0 := by
  rw [sigmaA_apply, gsvdCos_def]
  by_cases h1 : i.1 = j.1 ∧ i.1 < q₁
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦
      absurd ⟨h1.1, lt_of_lt_of_le h1.2 (Nat.le_add_right _ _)⟩ h), dite_eq_left (h1.1 ▸ h1.2)]
  · by_cases h2 : q₁ ≤ i.1 ∧ i.1 = j.1 ∧ i.1 < q₁ + q₂
    · have hij := h2.2.1
      rw [ite_eq_right h1, dite_eq_left h2, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hij, h2.2.2⟩ h),
        dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; simp only [hij]
    · have hnot : ¬ (i.1 = j.1 ∧ i.1 < q₁ + q₂) := fun h ↦
        if hlt : i.1 < q₁ then h1 ⟨h.1, hlt⟩ else h2 ⟨Nat.le_of_not_lt hlt, h.1, h.2⟩
      rw [ite_eq_right h1, dite_eq_right h2, ite_eq_right hnot]

private lemma gsvd_gram_and_eigendecomp {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M = Aᵀ * A + Lᵀ * L) (D : PaperGSVD A L) :
    let d : Fin m → ℝ := fun i ↦
      if hi : i.1 < D.q₁ + D.q₂ then
        (gsvdCos (D.q₁ + D.q₂ + D.q₃) D.q₁ D.q₂ D.cMid
          ⟨i.1, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩) ^ 2
      else 0
    A = (D.P_A * factorCA (m := m) D.le_n D.q₁ D.q₂ D.cMid * D.Xᵀ) * M ∧
      A * M.pinv * Aᵀ = D.P_A * Matrix.diagonal d * D.P_Aᵀ := by
  intro d; let r := D.q₁ + D.q₂ + D.q₃
  let CA : Matrix (Fin m) (Fin n) ℝ := factorCA (m := m) D.le_n D.q₁ D.q₂ D.cMid
  let SL : Matrix (Fin p) (Fin n) ℝ := factorSL (p := p) D.le_n D.q₁ D.q₂ D.sMid
  let Ir : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun j : Fin n ↦ if j.1 < r then 1 else 0
  have hPA_orth : D.P_Aᵀ * D.P_A = 1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp D.P_A_mem_orth
  have hPL_orth : D.P_Lᵀ * D.P_L = 1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp D.P_L_mem_orth
  have hX_det : IsUnit D.X.det := (Matrix.isUnit_iff_isUnit_det D.X).mp D.X_isUnit
  have hpad_mul : ∀ {q : ℕ} (B : Matrix (Fin q) (Fin r) ℝ) (i j : Fin n),
      ((Matrix.padColsZero D.le_n B)ᵀ * Matrix.padColsZero D.le_n B) i j =
        if hi : i.1 < r then if hj : j.1 < r then (Bᵀ * B) ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else 0 := fun B i j ↦ by
    rw [Matrix.mul_apply]; by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;>
      simp [r, hi, hj, Matrix.padColsZero_apply, Matrix.mul_apply]
  have hCASL : CAᵀ * CA + SLᵀ * SL = Ir := by
    have hSig := Matrix.gsvdSigmaB_transpose_mul_self_add_sigmaC (p := p) (k := r) D.le_m
      (by have := D.le_p; dsimp [r]; omega) (fun i ↦ (D.mid_spec i).2.2.2.2)
    ext i j; rw [Matrix.add_apply]; dsimp only [CA, SL, Ir]; rw [Matrix.diagonal_apply]
    rw [factorCA_def, factorSL_def, sigmaA_def, sigmaL_def, hpad_mul _ i j, hpad_mul _ i j]
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
    · have hSigij := congrFun (congrFun hSig ⟨i.1, hi⟩) ⟨j.1, hj⟩
      dsimp only [r] at hSigij; rw [Matrix.add_apply, Matrix.one_apply] at hSigij
      simp only [hi, hj, ↓reduceDIte, ↓reduceIte, hSigij]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
      · simp only [hij, show (⟨i.1, hi⟩ : Fin r) ≠ ⟨j.1, hj⟩ from fun h ↦
          hij (Fin.ext (Fin.mk.inj h)), ↓reduceIte]
    · simp only [hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceDIte, ↓reduceIte, add_zero]
    · simp only [hi, show i ≠ j from fun h ↦ hi (h ▸ hj), ↓reduceDIte, ↓reduceIte, add_zero]
    · simp only [hi, ↓reduceDIte, ↓reduceIte, add_zero, ite_self]
  have hM_eq : M = (D.X⁻¹)ᵀ * Ir * D.X⁻¹ := calc
    M = (D.P_A * CA * D.X⁻¹)ᵀ * (D.P_A * CA * D.X⁻¹) +
          (D.P_L * SL * D.X⁻¹)ᵀ * (D.P_L * SL * D.X⁻¹) := by
          rw [hM]; conv_lhs => arg 2; rw [D.L_eq]
          conv_lhs => arg 1; rw [D.A_eq]
    _ = (D.X⁻¹)ᵀ * CAᵀ * (D.P_Aᵀ * D.P_A) * CA * D.X⁻¹ +
          (D.X⁻¹)ᵀ * SLᵀ * (D.P_Lᵀ * D.P_L) * SL * D.X⁻¹ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (D.X⁻¹)ᵀ * Ir * D.X⁻¹ := by
          rw [hPA_orth, hPL_orth, Matrix.mul_one, Matrix.mul_one, ← hCASL, Matrix.mul_add,
            Matrix.add_mul]; simp only [Matrix.mul_assoc]
  have hCA_Ir : CA * Ir = CA := by
    ext i j; simp only [CA, Ir, Matrix.mul_diagonal, factorCA_apply]; split_ifs <;> simp
  have hXt_inv : D.Xᵀ * (D.X⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, D.X.nonsing_inv_mul hX_det, Matrix.transpose_one]
  have hA_fac : A = (D.P_A * CA * D.Xᵀ) * M := by
    rw [hM_eq]; conv_lhs => rw [D.A_eq]; change D.P_A * CA * D.X⁻¹; rw [← hCA_Ir]
    rw [show D.P_A * (CA * Ir) * D.X⁻¹ = D.P_A * CA * (D.Xᵀ * (D.X⁻¹)ᵀ) * Ir * D.X⁻¹ by
      rw [hXt_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]]; simp only [Matrix.mul_assoc]
  have hCACAt : CA * CAᵀ = Matrix.diagonal d := by
    ext i₁ i₂; rw [Matrix.mul_apply, Matrix.diagonal_apply]; by_cases hi : i₁ = i₂
    · subst hi; simp only [↓reduceIte, Matrix.transpose_apply, CA, factorCA_apply,
        sigmaA_apply_eq_gsvdCos]
      by_cases hi12 : i₁.1 < D.q₁ + D.q₂
      · have hir : i₁.1 < D.q₁ + D.q₂ + D.q₃ := Nat.lt_of_lt_of_le hi12 (Nat.le_add_right _ _)
        let jn : Fin n := ⟨i₁.1, Nat.lt_of_lt_of_le hir D.le_n⟩
        rw [Finset.sum_eq_single jn (fun j _ hj ↦ by
          simp only [show i₁.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm), false_and, ↓reduceIte,
            mul_zero, dite_eq_ite, ite_self]) (fun hn ↦ absurd (Finset.mem_univ jn) hn)]
        dsimp only [jn]; simp [hir, hi12, d, sq]
      · rw [show d i₁ = 0 from by simp [d, hi12]]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hi12]
    · simp only [hi, ↓reduceIte, Matrix.transpose_apply, CA, factorCA_apply,
        sigmaA_apply_eq_gsvdCos]
      exact Finset.sum_eq_zero fun j _ ↦ by
        split_ifs <;> first | exact absurd (Fin.ext (by omega)) hi | simp
  have hM_symm : M.IsSymm := by
    rw [hM, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨hA_fac, ?_⟩
  calc A * M.pinv * Aᵀ
      = ((D.P_A * CA * D.Xᵀ) * M) * M.pinv * ((D.P_A * CA * D.Xᵀ) * M)ᵀ := by
          conv_lhs => rw [hA_fac]
    _ = (D.P_A * CA * D.Xᵀ) * (M * M.pinv * M) * (D.X * CAᵀ * D.P_Aᵀ) := by
          rw [Matrix.transpose_mul, hM_symm.eq, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    _ = D.P_A * CA * (D.Xᵀ * (D.X⁻¹)ᵀ) * Ir * (D.X⁻¹ * D.X) * CAᵀ * D.P_Aᵀ := by
          rw [Matrix.mul_pinv_mul_self, hM_eq]; simp only [Matrix.mul_assoc]
    _ = D.P_A * (CA * CAᵀ) * D.P_Aᵀ := by
          rw [hXt_inv, D.X.nonsing_inv_mul hX_det, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc CA, hCA_Ir]
    _ = D.P_A * Matrix.diagonal d * D.P_Aᵀ := by rw [hCACAt]

/-- **Lemma 4.1 (`\label{lem:deg}`)**: for $M = A^\top A + L^\top L$ and a GSVD $D$ of $\{A, L\}$
with active GSVD eigenvalue count $s = \mathrm{numNonzeroGSVDProj}\ D\ b$:
- $\mathrm{deg}_{M^\dag A^\top A}(M^\dag A^\top b) = s$ unconditionally for all
  $b \in \mathbb{R}^m$,
- $\mathrm{deg}_{A M^\dag A^\top}(b) = s$ when $b \in \mathcal{R}(A M^\dag A^\top)$, and
- $\mathrm{deg}_{A M^\dag A^\top}(b) = s + 1$ when $b \notin \mathcal{R}(A M^\dag A^\top)$. -/
theorem vectorDegree_eq_numNonzeroProj {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M = Aᵀ * A + Lᵀ * L) (D : PaperGSVD A L) (b : Fin m → ℝ) :
    vectorDegree (M.pinv * Aᵀ * A) (M.pinv *ᵥ (Aᵀ *ᵥ b)) = numNonzeroGSVDProj D b ∧
      (b ∈ LinearMap.range (A * M.pinv * Aᵀ).mulVecLin →
        vectorDegree (A * M.pinv * Aᵀ) b = numNonzeroGSVDProj D b) ∧
      (b ∉ LinearMap.range (A * M.pinv * Aᵀ).mulVecLin →
        vectorDegree (A * M.pinv * Aᵀ) b = numNonzeroGSVDProj D b + 1) := by
  classical
  let d : Fin m → ℝ := fun i ↦ if hi : i.1 < D.q₁ + D.q₂ then
    (gsvdCos (D.q₁ + D.q₂ + D.q₃) D.q₁ D.q₂ D.cMid
      ⟨i.1, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩) ^ 2 else 0
  obtain ⟨hA_fac, hAMA_eq⟩ := gsvd_gram_and_eigendecomp hM D
  have hPA_orth_r : D.P_A * D.P_Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ ℝ).mp D.P_A_mem_orth
  have hPA_orth : D.P_Aᵀ * D.P_A = 1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp D.P_A_mem_orth
  let Λ := activeGSVDEigenvalues D b; let s := Λ.card; let c : Fin m → ℝ := D.P_Aᵀ *ᵥ b
  let v_lam : ℝ → (Fin m → ℝ) := fun lam i ↦ if d i = lam then c i else 0
  let v₀ : Fin m → ℝ := fun i ↦ if ¬ i.1 < D.q₁ + D.q₂ then c i else 0
  let w : ℝ → (Fin m → ℝ) := fun lam ↦ D.P_A *ᵥ v_lam lam; let w₀ : Fin m → ℝ := D.P_A *ᵥ v₀
  have hd_pos : ∀ {i : Fin m}, i.1 < D.q₁ + D.q₂ → 0 < d i := fun {i} hi ↦ by
    simp only [d, hi, ↓reduceDIte, gsvdCos_def]; split_ifs
    exacts [by norm_num, sq_pos_of_pos (D.mid_spec ⟨i.1 - D.q₁, by omega⟩).1]
  have hΛ_pos : ∀ lam ∈ Λ, 0 < lam := fun _ hlam ↦
    let ⟨_, hi, h⟩ := Finset.mem_image.mp hlam; h ▸ hd_pos (Finset.mem_filter.mp hi).2.1
  have hw_linIndep : LinearIndependent ℝ (fun a : Fin s ↦ w ((Λ.equivFin.symm a).1)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg a
    rcases Finset.mem_image.mp (Λ.equivFin.symm a).2 with ⟨i₀, hi₀, hdi₀⟩
    change d i₀ = (Λ.equivFin.symm a).1 at hdi₀
    have hcoord := congrFun (congrArg (D.P_Aᵀ *ᵥ ·) hg) i₀
    simp only [w, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPA_orth,
      Matrix.one_mulVec, Matrix.mulVec_zero, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hcoord
    rw [Finset.sum_eq_single a (fun b' _ hb' ↦ by
      have hne : d i₀ ≠ (Λ.equivFin.symm b').1 :=
        hdi₀.symm ▸ fun h ↦ hb' ((Λ.equivFin.symm).injective (Subtype.ext h.symm))
      simp [v_lam, hne]) (fun h ↦ absurd (Finset.mem_univ a) h)] at hcoord
    dsimp only [v_lam] at hcoord; rw [ite_eq_left_iff.mpr fun h ↦ absurd hdi₀ h] at hcoord
    exact (mul_eq_zero.mp hcoord).resolve_right (by
      simpa [c, Matrix.mulVec, dotProduct, mul_comm] using (Finset.mem_filter.mp hi₀).2.2)
  have hb_decomp : b = w₀ + ∑ a : Fin s, w ((Λ.equivFin.symm a).1) := by
    have hsplit : c = v₀ + ∑ a : Fin s, v_lam ((Λ.equivFin.symm a).1) := by
      ext j; simp only [Pi.add_apply, Finset.sum_apply, v₀, v_lam]
      by_cases hj : j.1 < D.q₁ + D.q₂
      · simp only [hj, not_true_eq_false, ↓reduceIte, zero_add]
        by_cases hcj : c j = 0
        · simp [hcj]
        · let a₀ : Fin s := Λ.equivFin ⟨d j, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hj, by simpa [c, Matrix.mulVec, dotProduct, mul_comm] using hcj⟩,
            rfl⟩⟩
          rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ ite_eq_right fun h ↦ absurd
            ((Λ.equivFin.symm).injective (Subtype.ext (by simpa [a₀] using h.symm))) ha)
            (fun h ↦ absurd (Finset.mem_univ a₀) h)]; simp [a₀]
      · have hdj : d j = 0 := by simp [d, hj]
        have hsum0 : (∑ a : Fin s, if d j = (Λ.equivFin.symm a).1 then c j else 0) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by
            rw [hdj, ite_eq_right_iff]; intro h
            exact absurd (Eq.symm h) (hΛ_pos _ (Λ.equivFin.symm a).2).ne'
        simp [hj, hsum0]
    rw [show b = D.P_A *ᵥ c by rw [Matrix.mulVec_mulVec, hPA_orth_r, Matrix.one_mulVec], hsplit,
      Matrix.mulVec_add, Matrix.mulVec_sum]
  have hHA_pow_diag : ∀ j : ℕ,
      (A * M.pinv * Aᵀ) ^ j = D.P_A * Matrix.diagonal (fun i ↦ d i ^ j) * D.P_Aᵀ := fun j ↦ by
    induction j with
    | zero => simp [hPA_orth_r]
    | succ j ih =>
      rw [pow_succ', ih, hAMA_eq, show (D.P_A * Matrix.diagonal d * D.P_Aᵀ) *
          (D.P_A * Matrix.diagonal (fun i ↦ d i ^ j) * D.P_Aᵀ) = D.P_A * (Matrix.diagonal d *
          (D.P_Aᵀ * D.P_A) * Matrix.diagonal (fun i ↦ d i ^ j)) * D.P_Aᵀ by
        simp only [Matrix.mul_assoc], hPA_orth, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      simp only [pow_succ']
  have hHA_proj : ∀ (v : Fin m → ℝ) (j : ℕ), ((A * M.pinv * Aᵀ) ^ j) *ᵥ (D.P_A *ᵥ v) =
      D.P_A *ᵥ (Matrix.diagonal (fun i ↦ d i ^ j) *ᵥ v) := fun v j ↦ by
    rw [hHA_pow_diag, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc D.P_A,
      hPA_orth, Matrix.mul_one, Matrix.mulVec_mulVec]
  have hHA_w : ∀ (lam : ℝ) (j : ℕ), ((A * M.pinv * Aᵀ) ^ j) *ᵥ w lam = lam ^ j • w lam := by
    intro lam j; dsimp [w]; rw [hHA_proj, ← Matrix.mulVec_smul]; congr 1; ext i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, v_lam]
    split_ifs with h <;> simp [h]
  have hHA_w₀ : ∀ j : ℕ, ((A * M.pinv * Aᵀ) ^ j) *ᵥ w₀ = if j = 0 then w₀ else 0 := by
    intro j; rcases j with _ | j; · simp
    simp only [Nat.succ_ne_zero, ↓reduceIte]; dsimp [w₀]
    rw [hHA_proj, show Matrix.diagonal (fun i ↦ d i ^ (j + 1)) *ᵥ v₀ = 0 by
      ext i; simp only [Matrix.mulVec_diagonal, Pi.zero_apply, v₀]
      by_cases hi : i.1 < D.q₁ + D.q₂ <;> simp [d, hi], Matrix.mulVec_zero]
  have hMpinvAt_w₀ : M.pinv *ᵥ (Aᵀ *ᵥ w₀) = 0 := by
    rw [show Aᵀ *ᵥ w₀ = 0 by
      conv_lhs => rw [hA_fac]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose]; dsimp [w₀]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; rw [hPA_orth, Matrix.mul_one]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, show (factorCA D.le_n D.q₁ D.q₂
          D.cMid)ᵀ *ᵥ v₀ = 0 by
        ext col; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, factorCA_apply,
          sigmaA_apply_eq_gsvdCos, Pi.zero_apply, v₀]
        exact Finset.sum_eq_zero fun i _ ↦ by by_cases h1 : i.1 < D.q₁ + D.q₂ <;> simp [h1],
        Matrix.mulVec_zero, Matrix.mulVec_zero], Matrix.mulVec_zero]
  have hMpinvAt_inj : ∀ y ∈ LinearMap.range (A * M.pinv * Aᵀ).mulVecLin,
      M.pinv *ᵥ (Aᵀ *ᵥ y) = 0 → y = 0 := by
    rintro _ ⟨z, rfl⟩ hy
    have hHz : ((A * M.pinv * Aᵀ) ^ 2) *ᵥ z = 0 := by
      rw [sq, ← Matrix.mulVec_mulVec, show (A * M.pinv * Aᵀ) *ᵥ ((A * M.pinv * Aᵀ) *ᵥ z) =
        A *ᵥ (M.pinv *ᵥ (Aᵀ *ᵥ ((A * M.pinv * Aᵀ).mulVecLin z))) by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc], hy,
        Matrix.mulVec_zero]
    rw [hHA_pow_diag 2, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] at hHz
    have hdiag2 := congrArg (D.P_Aᵀ *ᵥ ·) hHz
    rw [Matrix.mulVec_mulVec, hPA_orth, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_zero] at hdiag2
    change (A * M.pinv * Aᵀ) *ᵥ z = 0
    rw [hAMA_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      show Matrix.diagonal d *ᵥ (D.P_Aᵀ *ᵥ z) = 0 by
        ext i; have hi := congrFun hdiag2 i
        simp only [Matrix.mulVec_diagonal, Pi.zero_apply, sq_eq_zero_iff, mul_eq_zero] at hi ⊢
        exact hi.imp id id, Matrix.mulVec_zero]
  have hw_range : ∀ a : Fin s,
      w ((Λ.equivFin.symm a).1) ∈ LinearMap.range (A * M.pinv * Aᵀ).mulVecLin := fun a ↦
    ⟨(Λ.equivFin.symm a).1⁻¹ • w _, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, show (A * M.pinv * Aᵀ) *ᵥ w _ =
        (Λ.equivFin.symm a).1 • w _ by simpa using hHA_w _ 1, smul_smul,
        inv_mul_cancel₀ (hΛ_pos _ (Λ.equivFin.symm a).2).ne', one_smul]⟩
  let u : Fin s → (Fin n → ℝ) := fun a ↦ M.pinv *ᵥ (Aᵀ *ᵥ w ((Λ.equivFin.symm a).1))
  have hu_linIndep : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]; intro g hg a
    exact Fintype.linearIndependent_iff.mp hw_linIndep g (hMpinvAt_inj _
      (Submodule.sum_mem _ fun b' _ ↦ Submodule.smul_mem _ _ (hw_range b')) (by
        simpa only [Matrix.mulVec_sum, Matrix.mulVec_smul] using hg)) a
  let μ : Fin s → ℝ := fun a ↦ (Λ.equivFin.symm a).1
  have hμ_inj : Function.Injective μ := fun _ _ h ↦ (Λ.equivFin.symm).injective (Subtype.ext h)
  have hdeg_HM : vectorDegree (M.pinv * Aᵀ * A) (M.pinv *ᵥ (Aᵀ *ᵥ b)) = s := by
    let HM := M.pinv * Aᵀ * A; let v0 := M.pinv *ᵥ (Aᵀ *ᵥ b)
    refine vectorDegree_eq_of_vandermonde_decomp HM v0 hμ_inj hu_linIndep fun j ↦ ?_
    have hcomm : (HM.mulVecLin ^ j) v0 = M.pinv *ᵥ (Aᵀ *ᵥ (((A * M.pinv * Aᵀ) ^ j) *ᵥ b)) := by
      induction j with
      | zero => simp [v0]
      | succ j ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', Matrix.mulVec_mulVec]
        simp only [HM, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hcomm, hb_decomp, Matrix.mulVec_add, hHA_w₀, Matrix.mulVec_add, Matrix.mulVec_add,
      show M.pinv *ᵥ (Aᵀ *ᵥ (if j = 0 then w₀ else 0)) = 0 from by split_ifs <;> simp [hMpinvAt_w₀],
      zero_add]; simp only [Matrix.mulVec_sum, hHA_w, Matrix.mulVec_smul, u, μ]
  have hb_mem_range : b ∈ LinearMap.range (A * M.pinv * Aᵀ).mulVecLin ↔ w₀ = 0 := by
    refine ⟨?_, fun hw₀0 ↦ by
      rw [hb_decomp, hw₀0, zero_add]; exact Submodule.sum_mem _ fun a _ ↦ hw_range a⟩
    rintro ⟨z, hz⟩; have hcoord := congrArg (D.P_Aᵀ *ᵥ ·) hz
    rw [Matrix.mulVecLin_apply, hAMA_eq] at hcoord
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc] at hcoord
    rw [← Matrix.mul_assoc D.P_Aᵀ D.P_A, hPA_orth, Matrix.one_mul] at hcoord
    suffices v₀ = 0 by simp [w₀, this]
    ext i; simp only [v₀, Pi.zero_apply]; by_cases hi : i.1 < D.q₁ + D.q₂; · simp [hi]
    simp only [hi, not_false_eq_true, ↓reduceIte]; have hci' := congrFun hcoord i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hci'
    simp only [hi, ↓reduceDIte, zero_mul] at hci'; exact hci'.symm
  let HA := A * M.pinv * Aᵀ
  refine ⟨hdeg_HM, fun hb_range ↦ ?_, fun hb_range ↦ ?_⟩
  · refine vectorDegree_eq_of_vandermonde_decomp HA b hμ_inj hw_linIndep fun j ↦ ?_
    rw [← pow_mulVec_eq_pow_mulVecLin]; conv_lhs => rw [hb_decomp]
    rw [hb_mem_range.mp hb_range, zero_add, Matrix.mulVec_sum]; simp [HA, hHA_w, μ]; rfl
  · have hw₀_ne : w₀ ≠ 0 := mt hb_mem_range.mpr hb_range
    let wExt : Fin (s + 1) → (Fin m → ℝ) := Fin.cons w₀ (fun a ↦ w ((Λ.equivFin.symm a).1))
    let μExt : Fin (s + 1) → ℝ := Fin.cons 0 μ
    have hwExt_li : LinearIndependent ℝ wExt := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have horth₀ : ∀ a : Fin s, dotProduct w₀ (w ((Λ.equivFin.symm a).1)) = 0 := fun a ↦ by
        dsimp [w₀, w]; rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec D.P_A,
          Matrix.mulVec_mulVec, hPA_orth, Matrix.one_mulVec]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases h1 : i.1 < D.q₁ + D.q₂; · simp [v_lam, v₀, h1]
        have hne : d i ≠ (Λ.equivFin.symm a).1 := by
          rw [show d i = 0 from by simp [d, h1]]; exact (hΛ_pos _ (Λ.equivFin.symm a).2).ne'.symm
        simp [v_lam, v₀, hne]
      have hg0 : g 0 = 0 := by
        have hdot := congrArg (dotProduct w₀) hg
        simp only [Fin.sum_univ_succ, wExt, Fin.cons_zero, Fin.cons_succ, dotProduct_add,
          dotProduct_smul, dotProduct_sum, dotProduct_zero, smul_eq_mul] at hdot
        rw [Finset.sum_eq_zero fun a _ ↦ by rw [horth₀ a, mul_zero], add_zero, mul_eq_zero] at hdot
        exact hdot.resolve_right (mt dotProduct_self_eq_zero.mp hw₀_ne)
      rw [Fin.sum_univ_succ, hg0, zero_smul, zero_add] at hg
      exact Fin.cases hg0 (Fintype.linearIndependent_iff.mp hw_linIndep _ hg)
    have hμExt_inj : Function.Injective μExt := by
      intro x y hxy; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨a, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨b', rfl⟩
      · rfl
      · exfalso; have := hΛ_pos _ (Λ.equivFin.symm b').2; simp [μExt, μ] at hxy; linarith
      · exfalso; have := hΛ_pos _ (Λ.equivFin.symm a).2; simp [μExt, μ] at hxy; linarith
      · exact congrArg Fin.succ (hμ_inj (by simpa [μExt, μ] using hxy))
    refine vectorDegree_eq_of_vandermonde_decomp HA b hμExt_inj hwExt_li fun j ↦ ?_
    rw [← pow_mulVec_eq_pow_mulVecLin]; conv_lhs => rw [hb_decomp]
    rw [Matrix.mulVec_add, Matrix.mulVec_sum, hHA_w₀, Fin.sum_univ_succ]
    simp only [HA, hHA_w, wExt, μExt]
    rw [show (if j = 0 then w₀ else 0) = μExt 0 ^ j • wExt 0 by cases j <;> simp [wExt, μExt]]; rfl

/-! ### 5. Theorem 4.1: Exact Finite Termination of `gGKB` (`\label{thm:gGKB_terminate}`) -/

private lemma linearIndependent_cols_of_gram_eq_one {p k : ℕ}
    (X : Matrix (Fin p) (Fin k) ℝ) (W : Matrix (Fin p) (Fin p) ℝ) (h : Xᵀ * W * X = 1) :
    LinearIndependent ℝ (fun j : Fin k ↦ fun r ↦ X r j) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hXg : X *ᵥ g = 0 := by ext r; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg r
  have h1g : (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ g = 0 := by
    rw [← h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hXg, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  rw [Matrix.one_mulVec] at h1g; exact fun j ↦ congrFun h1g j

/-- Existence of a termination index $k \le \min(m, \mathrm{rank}(M))$ where
$\alpha_{k+1} \beta_{k+1} = 0$ whenever `M.PosSemidef` and `G.PosDef`. -/
theorem exists_ggkb_terminate {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (b : Fin m → ℝ) :
    ∃ k ≤ min m M.rank, ggkbAlpha A M G b k * ggkbBeta A M G b k = 0 := by
  by_contra hno; push Not at hno; let K := min m M.rank + 1
  have hnb : ∀ i < K, ggkbAlpha A M G b i ≠ 0 ∧ ggkbBeta A M G b i ≠ 0 :=
    fun i hi ↦ mul_ne_zero_iff.mp (hno i (Nat.lt_succ_iff.mp hi))
  obtain ⟨hV_orth, hU_orth, _, _⟩ := ggkb_orthonormal_and_krylov hM hG b hnb
  have hKm : K ≤ m := by simpa using (linearIndependent_cols_of_gram_eq_one
    (ggkbUMat A M G b K) G hU_orth).fintype_card_le_finrank
  have hV_li := linearIndependent_cols_of_gram_eq_one (ggkbVMat A M G b K) M hV_orth
  have hKr : K ≤ M.rank := by
    have hle : Submodule.span ℝ (Set.range fun j : Fin K ↦ fun r ↦ ggkbVMat A M G b K r j) ≤
        LinearMap.range M.mulVecLin := Submodule.span_le.mpr <| by
      rintro _ ⟨j, rfl⟩; exact (ggkb_mem_range hM G b j.1).1
    have hfin := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hV_li, Fintype.card_fin] at hfin
    exact hfin
  have : K ≤ min m M.rank := le_min hKm hKr; dsimp [K] at this; omega

/-- The termination step $k_t = \min\{k : \alpha_{k+1} \beta_{k+1} = 0\}$ of `gGKB` (Eq. (4.6),
`\label{gGKB_termi}`). -/
@[expose] noncomputable def ggkbTermIdx {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ggkbAlpha A M G b k * ggkbBeta A M G b k = 0 then Nat.find h else 0

/-- Definitional expansion of `ggkbTermIdx`. -/
theorem ggkbTermIdx_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    ggkbTermIdx A M G b = by
      classical
      exact if h : ∃ k : ℕ, ggkbAlpha A M G b k * ggkbBeta A M G b k = 0 then Nat.find h else 0 :=
  by classical simp only [ggkbTermIdx]

private lemma ggkbTermIdx_find_props {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (b : Fin m → ℝ) :
    ggkbTermIdx A M G b ≤ min m M.rank ∧
      ggkbAlpha A M G b (ggkbTermIdx A M G b) * ggkbBeta A M G b (ggkbTermIdx A M G b) = 0 ∧
      ∀ i < ggkbTermIdx A M G b, ggkbAlpha A M G b i ≠ 0 ∧ ggkbBeta A M G b i ≠ 0 := by
  classical
  obtain ⟨k, hk_min, hk_eq⟩ := exists_ggkb_terminate hM hG b
  have hex : ∃ k : ℕ, ggkbAlpha A M G b k * ggkbBeta A M G b k = 0 := ⟨k, hk_eq⟩
  rw [ggkbTermIdx_def, dite_eq_left hex]
  exact ⟨(Nat.find_min' hex hk_eq).trans hk_min, Nat.find_spec hex,
    fun _ hi ↦ mul_ne_zero_iff.mp (Nat.find_min hex hi)⟩

/-- Dimensional upper bound `ggkbTermIdx A M G b ≤ min m M.rank` when `M.PosSemidef` and
`G.PosDef`. -/
theorem ggkbTermIdx_le_min {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (b : Fin m → ℝ) :
    ggkbTermIdx A M G b ≤ min m M.rank := (ggkbTermIdx_find_props hM hG b).1

/-- At `k = ggkbTermIdx A M G b`, the termination condition $\alpha_{k+1} \beta_{k+1} = 0$
holds. -/
theorem ggkbTermIdx_spec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (b : Fin m → ℝ) :
    ggkbAlpha A M G b (ggkbTermIdx A M G b) * ggkbBeta A M G b (ggkbTermIdx A M G b) = 0 :=
  (ggkbTermIdx_find_props hM hG b).2.1

/-- Strict positivity/nonvanishing of $\alpha_{i+1}$ and $\beta_{i+1}$ before `ggkbTermIdx`. -/
theorem ggkb_ne_zero_of_lt_ggkbTermIdx {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (b : Fin m → ℝ)
    {i : ℕ} (hi : i < ggkbTermIdx A M G b) :
    ggkbAlpha A M G b i ≠ 0 ∧ ggkbBeta A M G b i ≠ 0 := (ggkbTermIdx_find_props hM hG b).2.2 i hi

/-- **Theorem 4.1 (`\label{thm:gGKB_terminate}`)**: for $G = I_m$, $M = A^\top A + L^\top L$, and a
GSVD $D$ of $\{A, L\}$, the termination index `ggkbTermIdx A M 1 b` of `gGKB` equals the number
$s = \mathrm{numNonzeroGSVDProj}\ D\ b$ of distinct positive eigenvalues $\lambda$ of
$A M^\dag A^\top$ whose eigenspace projection $\mathcal{P}_{\mathcal{G}_\lambda} b$ is nonzero. -/
theorem ggkbTermIdx_eq_numNonzeroProj {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M = Aᵀ * A + Lᵀ * L) (D : PaperGSVD A L) (b : Fin m → ℝ) :
    ggkbTermIdx A M 1 b = numNonzeroGSVDProj D b := by
  have hM_psd : M.PosSemidef := hM ▸ (Matrix.posSemidef_conjTranspose_mul_self A).add
    (Matrix.posSemidef_conjTranspose_mul_self L)
  have hG_pd : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := Matrix.PosDef.one
  let kt := ggkbTermIdx A M 1 b; let HM := M.pinv * Aᵀ * A; let v0 := M.pinv *ᵥ (Aᵀ *ᵥ b)
  rw [← (vectorDegree_eq_numNonzeroProj hM D b).1]
  have hnb : ∀ i < kt, ggkbAlpha A M 1 b i ≠ 0 ∧ ggkbBeta A M 1 b i ≠ 0 :=
    fun i hi ↦ ggkb_ne_zero_of_lt_ggkbTermIdx hM_psd hG_pd b hi
  obtain ⟨hV_orth, _, hV_span, _⟩ := ggkb_orthonormal_and_krylov hM_psd hG_pd b hnb
  have hV_span' : Submodule.span ℝ (Set.range fun j : Fin kt ↦ ggkbV A M 1 b j.1) =
      Module.End.krylovSubspace HM.mulVecLin v0 kt := by
    simpa [HM, v0, ggkbVMat_apply, Matrix.mul_one, Matrix.one_mulVec] using hV_span
  have hle : kt ≤ vectorDegree HM v0 := by
    have hV_li := linearIndependent_cols_of_gram_eq_one (ggkbVMat A M 1 b kt) M hV_orth
    rw [← Fintype.card_fin kt, ← finrank_span_eq_card (by simpa [ggkbVMat_apply] using hV_li),
      hV_span', vectorDegree_def]
    exact Submodule.finrank_mono (by
      rw [← Module.End.iSup_krylovSubspace_eq_krylovSubmodule]; exact le_iSup _ kt)
  refine le_antisymm hle ?_
  have hterm := ggkbTermIdx_spec (A := A) hM_psd hG_pd b
  rcases Nat.eq_zero_or_pos kt with hkt0 | hkt_pos
  · have hv0_zero : v0 = 0 := by
      obtain ⟨hb0, _⟩ := ggkb_step_relations (A := A) hM_psd hG_pd b
      have hterm0 : ggkbAlpha A M 1 b 0 * ggkbBeta A M 1 b 0 = 0 := by simpa [kt, hkt0] using hterm
      rcases mul_eq_zero.mp hterm0 with hα0 | hβ0
      · rw [ggkbAlpha_zero, Matrix.one_mulVec] at hα0
        have hs0 := eq_zero_of_mNorm_eq_zero_of_mem_range hM_psd
          (pinv_mulVec_mem_range hM_psd.isHermitian.isSymm _) hα0
        rw [show v0 = ggkbBeta A M 1 b 0 • (M.pinv *ᵥ (Aᵀ *ᵥ ggkbU A M 1 b 0)) by
          rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, hb0], hs0, smul_zero]
      · have hb_zero : b = 0 := by rw [← hb0, hβ0, zero_smul]
        simp [v0, hb_zero]
    rw [vectorDegree_def, show Module.End.krylovSubmodule HM.mulVecLin v0 = ⊥ by
      rw [Module.End.krylovSubmodule_def, Submodule.span_eq_bot]; rintro _ ⟨_, rfl⟩
      simp [hv0_zero], finrank_bot]; exact Nat.zero_le _
  · have hv_mem : ∀ j < kt, ggkbV A M 1 b j ∈ Module.End.krylovSubspace HM.mulVecLin v0 kt :=
      fun j hj ↦ hV_span' ▸ Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    have hmap_le : (Module.End.krylovSubspace HM.mulVecLin v0 kt).map HM.mulVecLin ≤
        Module.End.krylovSubspace HM.mulVecLin v0 kt := by
      nth_rw 1 [← hV_span']; rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have h3 := ggkb_threeTerm_V (A := A) hM_psd hG_pd b j.1
      simp only [Matrix.mul_one] at h3; change HM *ᵥ ggkbV A M 1 b j.1 = _ at h3
      rw [Matrix.mulVecLin_apply, h3]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _
        (hv_mem j.1 j.2))) ?_
      · split_ifs; exacts [Submodule.zero_mem _, Submodule.smul_mem _ _ (hv_mem _ (by omega))]
      · rcases lt_or_eq_of_le (show j.1 + 1 ≤ kt from j.2) with hj1 | hlast
        · exact Submodule.smul_mem _ _ (hv_mem (j.1 + 1) hj1)
        · rw [hlast, show ggkbAlpha A M 1 b kt * ggkbBeta A M 1 b kt = 0 from hterm, zero_smul]
          exact Submodule.zero_mem _
    rw [vectorDegree_def, krylovSubmodule_eq_krylovSubspace_of_succ_eq HM v0
      ((Module.End.krylovSubspace_succ_eq_self_iff hkt_pos).mpr hmap_le), ← hV_span']
    exact (finrank_range_le_card (R := ℝ) fun j : Fin kt ↦ ggkbV A M 1 b j.1).trans
      (Fintype.card_fin kt).le

end Papers.arxiv_2404_00655
