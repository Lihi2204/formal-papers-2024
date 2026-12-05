module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijia Yang, Yong Xia, "Closing the duality
   gap of the generalized trace ratio problem", arXiv:2411.09187,
   https://arxiv.org/abs/2411.09187. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2411_09187.Defs

import PaperLib.Optimization.Conic.SymmFrobenius
import Papers.arxiv_2411_09187.MatrixSLemma

/-!
# SDP Relaxation Exactness and Strong Lagrangian Duality for `(GRS)` and `(NGTRP)`

This module formalizes semidefinite programming relaxation exactness for the generalized trace ratio
problem `(GTRP)`, zero Lagrangian duality gap for the redundant and scaled reformulation `(GRS)`,
strong Lagrangian duality for the non-homogeneous problem `(NGTRP)` via diagonal trace shifting,
and an explicit non-diagonal intended-domain non-vacuity witness.

Given positive definite matrices $G \in \mathbb{S}^{p \times p}$ and $A \in \mathbb{S}^{n \times n}$
with $0 < p \le n$ and a symmetric matrix $B \in \mathbb{S}^{n \times n}$, applying the matrix
S-lemma (`matrix_s_lemma_kronecker`) at $\mu = v(\mathrm{GTRP})$ yields symmetric
$M \in \mathbb{S}^{p \times p}$ and positive semidefinite $W \in \mathbb{S}^{n \times n}$
certifying SDP feasibility of $v(\mathrm{GTRP})$, closing both the SDP relaxation gap and the
Lagrangian duality gap of `(GRS)`.

## Main declarations

- **SDP relaxation exactness**: `gtrpSdpFeasible_gtrpValue`, `gtrpValue_eq_sdpValue`.
- **Zero Lagrangian duality gap for `(GRS)`**: `gtrpValue_le_grsDualValue`,
  `grsDualValue_eq_gtrpValue`, `grs_zero_duality_gap`.
- **Non-homogeneous `(NGTRP)` strong duality**: `ngtrp_zero_duality_gap`.
- **Intended-domain non-vacuity witness**: `intended_domain_nonvacuous`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2411.09187`):
- Section 2 (Theorem 2, Eq. (10), `\label{vGTRP}`): `gtrpSdpFeasible_gtrpValue`,
  `gtrpValue_eq_sdpValue`.
- Section 2 (Theorem 3, Eq. (12), `\label{DGS}`): `gtrpValue_le_grsDualValue`,
  `grsDualValue_eq_gtrpValue`, `grs_zero_duality_gap`.
- Section 3.2 (Remark 1, lines 1150–1174): `ngtrp_zero_duality_gap`.

## Formalization notes

- As documented in `Papers.arxiv_2411_09187.Defs` (`ngtrpValue_eq_gtrpValue`,
  `ngtrp_paper_shift_ne`), the homogeneous reformulation of `(NGTRP)` in Section 3.2 (Remark 1)
  uses the exact diagonal shift $\tilde{A} = A + \frac{\alpha}{\mathrm{tr}(G)} I_n$ and
  $\tilde{B} = B + \frac{\beta}{\mathrm{tr}(G)} I_n$ without the extraneous factor $1 / p$,
  yielding `ngtrp_zero_duality_gap`.
-/

@[expose] public section

namespace Papers.arxiv_2411_09187

open scoped Kronecker Matrix MatrixOrder

/-! ### 1. SDP relaxation exactness -/

/-- When $0 < p \le n$, $G \in \mathbb{S}^{p \times p}$ and $A \in \mathbb{S}^{n \times n}$ are
positive definite, and $B \in \mathbb{S}^{n \times n}$ is symmetric, the optimal value
`gtrpValue G A B` is feasible for the SDP relaxation `gtrpSdpFeasible G A B`. -/
theorem gtrpSdpFeasible_gtrpValue {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    gtrpSdpFeasible G A B (gtrpValue G A B) := by
  set μ : ℝ := gtrpValue G A B
  have htr : ∀ X ∈ stiefelSet n p, 0 ≤ (G * Xᵀ * (μ • A - B) * X).trace :=
    (gtrpValue_le_iff_trace_nonneg hpos hp hG hA B μ).mp le_rfl
  have hEmpty :
      {X : Matrix (Fin n) (Fin p) ℝ | (G * Xᵀ * (μ • A - B) * X).trace < 0 ∧ Xᵀ * X = 1} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro X ⟨hlt, hXtX⟩
    have hnonneg := htr X ((mem_stiefelSet_iff).mpr hXtX)
    linarith
  have hGsymm : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  have hAsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hQsymm : (μ • A - B).IsSymm := (hAsymm.smul μ).sub hB
  obtain ⟨M, W, hM, hW, hK, htrMW⟩ := (matrix_s_lemma_kronecker hGsymm hQsymm).mp hEmpty
  have hkron :
      G ⊗ₖ (μ • A - B) = μ • (G ⊗ₖ A) - G ⊗ₖ B := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp
    ring
  rw [hkron] at hK
  rw [gtrpSdpFeasible_iff]
  exact ⟨M, W, hM, Matrix.nonneg_iff_posSemidef.mp hW, hK, htrMW⟩

/-- Exactness of the semidefinite programming relaxation of `(GTRP)`: when $0 < p \le n$,
$G \in \mathbb{S}^{p \times p}$ and $A \in \mathbb{S}^{n \times n}$ are positive definite, and
$B \in \mathbb{S}^{n \times n}$ is symmetric, `gtrpValue G A B = gtrpSdpValue G A B`. -/
theorem gtrpValue_eq_sdpValue {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    gtrpValue G A B = gtrpSdpValue G A B := by
  refine le_antisymm (gtrpValue_le_gtrpSdpValue hpos hp hG hA hB) ?_
  rw [gtrpSdpValue_def]
  exact csInf_le ⟨gtrpValue G A B, fun μ hμ ↦ le_of_gtrpSdpFeasible hpos hp hG hA hμ⟩
    (gtrpSdpFeasible_gtrpValue hpos hp hG hA hB)

/-! ### 2. Zero Lagrangian duality gap for `(GRS)` -/

/-- Kronecker quadratic-form identity for the residual between $\mu \mathrm{tr}(G X^\top A X)$ and
the numerator of `grsLagrangian G A B M W X`. -/
private lemma grsLagrangian_num_sub_eq_vec {n p : ℕ}
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsSymm)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (μ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    μ * (G * Xᵀ * A * X).trace -
        ((G * Xᵀ * B * X).trace - (M * (Xᵀ * X - 1)).trace + (W * (1 - X * Xᵀ)).trace) =
      X.vec ⬝ᵥ (μ • (G ⊗ₖ A) - G ⊗ₖ B + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W) *ᵥ X.vec - (M.trace + W.trace) := by
  have hMtr : (M * (Xᵀ * X - 1)).trace =
      X.vec ⬝ᵥ (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ X.vec - M.trace := by
    have h1 : M * (Xᵀ * X - 1) = M * Xᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * X - M := by
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    rw [h1, Matrix.trace_sub, trace_mul_transpose_mul_eq_vec hM 1 X]
  have hWtr : (W * (1 - X * Xᵀ)).trace =
      W.trace - X.vec ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W) *ᵥ X.vec := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, trace_mul_mul_transpose_eq_vec hW X]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [← trace_mul_transpose_mul_eq_vec hG A X, ← trace_mul_transpose_mul_eq_vec hG B X, hMtr, hWtr]
  ring

/-- If the `(GRS)` Lagrangian at symmetric `M` and positive semidefinite `W` is bounded above by
`μ` on all nonzero matrices `X`, then `(M, W)` certifies SDP feasibility `gtrpSdpFeasible G A B μ`.
-/
private lemma gtrpSdpFeasible_of_forall_grsLagrangian_le {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef) {μ : ℝ}
    (hle : ∀ X : Matrix (Fin n) (Fin p) ℝ, X ≠ 0 → grsLagrangian G A B M W X ≤ μ) :
    gtrpSdpFeasible G A B μ := by
  let K := μ • (G ⊗ₖ A) - G ⊗ₖ B + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
    (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W
  have hGsymm : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  have hAsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hWsymm : W.IsSymm := Matrix.isHermitian_iff_isSymm.mp hW.isHermitian
  have hquad_ne : ∀ X : Matrix (Fin n) (Fin p) ℝ, X ≠ 0 →
      M.trace + W.trace ≤ X.vec ⬝ᵥ K *ᵥ X.vec := by
    intro X hX
    have hden : 0 < (G * Xᵀ * A * X).trace := trace_pos_of_posDef hG hA hX
    have hLag := hle X hX
    rw [grsLagrangian_apply, div_le_iff₀ hden] at hLag
    have hexpand := grsLagrangian_num_sub_eq_vec hGsymm A B hM hWsymm μ X
    change μ * (G * Xᵀ * A * X).trace -
        ((G * Xᵀ * B * X).trace - (M * (Xᵀ * X - 1)).trace + (W * (1 - X * Xᵀ)).trace) =
      X.vec ⬝ᵥ K *ᵥ X.vec - (M.trace + W.trace) at hexpand
    linarith
  have htr : M.trace + W.trace ≤ 0 := by
    by_contra hpos_tr
    push Not at hpos_tr
    obtain ⟨X₀, hX₀⟩ := stiefelSet_nonempty hp
    have hX₀_ne : X₀ ≠ 0 := ne_zero_of_mem_stiefelSet hpos hX₀
    let c : ℝ := |X₀.vec ⬝ᵥ K *ᵥ X₀.vec| + 1
    have hc : 0 < c := by positivity
    let t : ℝ := Real.sqrt ((M.trace + W.trace) / (2 * c))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hpos_tr (by positivity))
    have htX_ne : t • X₀ ≠ 0 := smul_ne_zero ht_pos.ne' hX₀_ne
    have hq := hquad_ne (t • X₀) htX_ne
    have hvec : (t • X₀).vec = t • X₀.vec := by
      ext ⟨j, i⟩
      simp
    have hquad_smul : (t • X₀).vec ⬝ᵥ K *ᵥ (t • X₀).vec =
        t ^ 2 * (X₀.vec ⬝ᵥ K *ᵥ X₀.vec) := by
      rw [hvec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    have ht2 : t ^ 2 = (M.trace + W.trace) / (2 * c) := Real.sq_sqrt (by positivity)
    have hle_abs : X₀.vec ⬝ᵥ K *ᵥ X₀.vec ≤ c := by
      have h1 : X₀.vec ⬝ᵥ K *ᵥ X₀.vec ≤ |X₀.vec ⬝ᵥ K *ᵥ X₀.vec| := le_abs_self _
      linarith
    have hmul_lt : t ^ 2 * (X₀.vec ⬝ᵥ K *ᵥ X₀.vec) < M.trace + W.trace := by
      calc t ^ 2 * (X₀.vec ⬝ᵥ K *ᵥ X₀.vec)
        _ ≤ t ^ 2 * c := mul_le_mul_of_nonneg_left hle_abs (sq_nonneg t)
        _ = (M.trace + W.trace) / 2 := by
            rw [ht2]
            field_simp [hc.ne']
        _ < M.trace + W.trace := by linarith
    linarith
  have hKsymm : K.IsSymm := by
    change Kᵀ = K
    simp only [K, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      ← Matrix.kroneckerMap_transpose, hGsymm.eq, hAsymm.eq, hB.eq, hM.eq, hWsymm.eq,
      Matrix.transpose_one]
  have hKpsd : K.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hKsymm) fun v ↦ ?_
    simp only [star_trivial]
    by_contra hlt
    push Not at hlt
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hlt
    let X : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ v (j, i)
    have hXvec : X.vec = v := by
      ext ⟨j, i⟩
      simp [X]
    have hXne : X ≠ 0 := by
      intro hX0
      apply hv0
      rw [← hXvec, hX0]
      ext ⟨j, i⟩
      simp
    let c : ℝ := -(v ⬝ᵥ K *ᵥ v)
    have hc : 0 < c := neg_pos.mpr hlt
    let t : ℝ := Real.sqrt ((|M.trace + W.trace| + 1) / c)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos (by positivity) hc)
    have htX_ne : t • X ≠ 0 := smul_ne_zero ht_pos.ne' hXne
    have hq := hquad_ne (t • X) htX_ne
    have hvec : (t • X).vec = t • v := by
      rw [← hXvec]
      ext ⟨j, i⟩
      simp
    have hquad_smul : (t • X).vec ⬝ᵥ K *ᵥ (t • X).vec = t ^ 2 * (v ⬝ᵥ K *ᵥ v) := by
      rw [hvec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    have ht2 : t ^ 2 = (|M.trace + W.trace| + 1) / c := Real.sq_sqrt (by positivity)
    have hmul : t ^ 2 * (v ⬝ᵥ K *ᵥ v) = -(|M.trace + W.trace| + 1) := by
      rw [ht2]
      have hvK : v ⬝ᵥ K *ᵥ v ≠ 0 := hlt.ne
      dsimp [c]
      field_simp
    rw [hquad_smul, hmul] at hq
    linarith [neg_le_abs (M.trace + W.trace)]
  exact (gtrpSdpFeasible_iff G A B μ).mpr
    ⟨M, W, hM, hW, Matrix.nonneg_iff_posSemidef.mpr hKpsd, htr⟩

/-- Lower bound `(gtrpSdpValue G A B : EReal) ≤ grsDualValue G A B` linking the SDP relaxation
and the Lagrangian dual of `(GRS)`. -/
private lemma gtrpSdpValue_le_grsDualValue {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    (gtrpSdpValue G A B : EReal) ≤ grsDualValue G A B := by
  rw [grsDualValue_def]
  refine le_iInf fun ⟨M, hM⟩ ↦ le_iInf fun ⟨W, hW⟩ ↦ ?_
  set S : EReal := ⨆ X : {X : Matrix (Fin n) (Fin p) ℝ // X ≠ 0},
    ((grsLagrangian G A B M W X.1 : ℝ) : EReal)
  cases hS : S using EReal.rec with
  | bot =>
    obtain ⟨X₀, hX₀⟩ := stiefelSet_nonempty hp
    have hX₀_ne : X₀ ≠ 0 := ne_zero_of_mem_stiefelSet hpos hX₀
    have hle : ((grsLagrangian G A B M W X₀ : ℝ) : EReal) ≤ S :=
      le_iSup_of_le ⟨X₀, hX₀_ne⟩ le_rfl
    rw [hS] at hle
    exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.mp hle))
  | top => exact le_top
  | coe μ =>
    rw [EReal.coe_le_coe_iff, gtrpSdpValue_def]
    refine csInf_le ⟨gtrpValue G A B, fun ν hν ↦ le_of_gtrpSdpFeasible hpos hp hG hA hν⟩ ?_
    refine gtrpSdpFeasible_of_forall_grsLagrangian_le hpos hp hG hA hB hM hW fun X hX ↦ ?_
    have hle : ((grsLagrangian G A B M W X : ℝ) : EReal) ≤ S :=
      le_iSup_of_le ⟨X, hX⟩ le_rfl
    rw [hS, EReal.coe_le_coe_iff] at hle
    exact hle

/-- Weak Lagrangian duality between `(GTRP)` and the dual of `(GRS)`: when $0 < p \le n$,
$G \in \mathbb{S}^{p \times p}$ and $A \in \mathbb{S}^{n \times n}$ are positive definite, and
$B \in \mathbb{S}^{n \times n}$ is symmetric, `(gtrpValue G A B : EReal) ≤ grsDualValue G A B`. -/
theorem gtrpValue_le_grsDualValue {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    (gtrpValue G A B : EReal) ≤ grsDualValue G A B :=
  (EReal.coe_le_coe_iff.mpr (gtrpValue_le_gtrpSdpValue hpos hp hG hA hB)).trans
    (gtrpSdpValue_le_grsDualValue hpos hp hG hA hB)

/-- Upper bound `grsDualValue G A B ≤ (gtrpValue G A B : EReal)` certified by the SDP-feasible
multipliers at `gtrpValue G A B`. -/
private lemma grsDualValue_le_gtrpValue {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    grsDualValue G A B ≤ (gtrpValue G A B : EReal) := by
  set μ : ℝ := gtrpValue G A B
  obtain ⟨M, W, hMsymm, hWpsd, hK, htr⟩ :=
    (gtrpSdpFeasible_iff G A B μ).mp (gtrpSdpFeasible_gtrpValue hpos hp hG hA hB)
  have hGsymm : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  have hWsymm : W.IsSymm := Matrix.isHermitian_iff_isSymm.mp hWpsd.isHermitian
  rw [grsDualValue_def]
  refine iInf_le_of_le ⟨M, hMsymm⟩ (iInf_le_of_le ⟨W, hWpsd⟩ (iSup_le fun ⟨X, hX⟩ ↦ ?_))
  rw [EReal.coe_le_coe_iff, grsLagrangian_apply]
  have hden : 0 < (G * Xᵀ * A * X).trace := trace_pos_of_posDef hG hA hX
  rw [div_le_iff₀ hden]
  have hquad : 0 ≤ X.vec ⬝ᵥ
      (μ • (G ⊗ₖ A) - G ⊗ₖ B + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W) *ᵥ X.vec := by
    simpa only [star_trivial] using (Matrix.LE.le.posSemidef hK).dotProduct_mulVec_nonneg X.vec
  have hexpand := grsLagrangian_num_sub_eq_vec hGsymm A B hMsymm hWsymm μ X
  linarith

/-- Strong Lagrangian duality between `(GRS)` and `(GTRP)`: when $0 < p \le n$,
$G \in \mathbb{S}^{p \times p}$ and $A \in \mathbb{S}^{n \times n}$ are positive definite, and
$B \in \mathbb{S}^{n \times n}$ is symmetric,
`grsDualValue G A B = (gtrpValue G A B : EReal)`. -/
theorem grsDualValue_eq_gtrpValue {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    grsDualValue G A B = (gtrpValue G A B : EReal) :=
  le_antisymm (grsDualValue_le_gtrpValue hpos hp hG hA hB)
    (gtrpValue_le_grsDualValue hpos hp hG hA hB)

/-- Zero Lagrangian duality gap for `(GRS)`: when $0 < p \le n$, $G \in \mathbb{S}^{p \times p}$
and $A \in \mathbb{S}^{n \times n}$ are positive definite, and $B \in \mathbb{S}^{n \times n}$ is
symmetric, `grsDualValue G A B = (grsValue G A B : EReal)`. -/
theorem grs_zero_duality_gap {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    grsDualValue G A B = (grsValue G A B : EReal) := by
  rw [grsValue_eq_gtrpValue hG hA B]
  exact grsDualValue_eq_gtrpValue hpos hp hG hA hB

/-! ### 3. Non-homogeneous `(NGTRP)` strong duality -/

/-- Strong Lagrangian duality for the non-homogeneous generalized trace ratio problem `(NGTRP)`:
when $0 < p \le n$, $G \in \mathbb{S}^{p \times p}$ and $A \in \mathbb{S}^{n \times n}$ are
positive definite, $B \in \mathbb{S}^{n \times n}$ is symmetric, and $\alpha \ge 0$, the dual
value of `(GRS)` for the shifted pair
$(A + (\alpha / \mathrm{tr}(G)) I_n, B + (\beta / \mathrm{tr}(G)) I_n)$ equals
`(ngtrpValue G A B α β : EReal)`. -/
theorem ngtrp_zero_duality_gap {n p : ℕ} (hpos : 0 < p) (hp : p ≤ n)
    {G : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    grsDualValue G
        (A + (α / G.trace) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (B + (β / G.trace) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (ngtrpValue G A B α β : EReal) := by
  have hA' : (A + (α / G.trace) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    posDef_add_div_trace_one hpos hG hA hα
  have hB' : (B + (β / G.trace) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
    hB.add (Matrix.isSymm_one.smul (β / G.trace))
  rw [ngtrpValue_eq_gtrpValue hpos hG A B α β]
  exact grsDualValue_eq_gtrpValue hpos hp hG hA' hB'

/-! ### 4. Intended-domain non-vacuity witness -/

/-- Explicit non-diagonal intended-domain witness with $p = 2$, $n = 3$, positive definite $G$ and
$A$, and symmetric $B$ (all having nonzero off-diagonal entries), witnessing simultaneous SDP
exactness and zero Lagrangian duality gap for `(GRS)`. -/
theorem intended_domain_nonvacuous :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ),
      G.PosDef ∧ A.PosDef ∧ B.IsSymm ∧
        G 0 1 ≠ 0 ∧ A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧
        gtrpValue G A B = gtrpSdpValue G A B ∧
        grsDualValue G A B = (grsValue G A B : EReal) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![1, 2, 0], ![0, 0, 3]]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 2, 1], ![2, 0, -1], ![1, -1, 4]]
  have hG : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · have hquad : star x ⬝ᵥ G *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, G]
        ring
      rw [hquad]
      have hne : ¬ (x 0 = 0 ∧ x 1 = 0) := by
        rintro ⟨h0, h1⟩
        exact hx (by ext i; fin_cases i <;> simp [h0, h1])
      by_cases h0 : x 0 = 0
      · have h1 : x 1 ≠ 0 := fun h1 ↦ hne ⟨h0, h1⟩
        nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  have hA : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · have hquad :
          star x ⬝ᵥ A *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, A]
        ring
      rw [hquad]
      have hne : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := by
        rintro ⟨h0, h1, h2⟩
        exact hx (by ext i; fin_cases i <;> simp [h0, h1, h2])
      by_cases h0 : x 0 = 0
      · by_cases h1 : x 1 = 0
        · have h2 : x 2 ≠ 0 := fun h2 ↦ hne ⟨h0, h1, h2⟩
          nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (x 0 + x 1), sq_nonneg (x 0),
            sq_nonneg (x 1)]
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0),
            sq_nonneg (x 2)]
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1),
          sq_nonneg (x 2)]
  have hB : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨G, A, B, hG, hA, hB, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [G]
  · norm_num [A]
  · norm_num [B]
  · exact gtrpValue_eq_sdpValue (by norm_num) (by norm_num) hG hA hB
  · exact grs_zero_duality_gap (by norm_num) (by norm_num) hG hA hB

end Papers.arxiv_2411_09187
