/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.TwoBlockVAugmentation

/-!
# Two-Block Pfaffian Matrices and Theorem `\label{thm4.3}`

Formalization of the two-block Pfaffian matrices and Theorem `\label{thm4.3}`
(`stembridge_Mar29.tex`, lines 665–715, 789–800) of Zong-Jun Yao and Shi-Hao Li, *Non-intersecting
path explanation for block Pfaffians and applications into skew-orthogonal polynomials*
(`arXiv:2404.00281`, `stembridge_Mar29.tex`):

1. **Block Pfaffian Matrices (`TwoBlockMatrices`)**: `twoBlockQ`, `twoBlockQtilde`, `twoBlockH`,
   `twoBlockQCol`, `twoBlockQtildeCol` (repaired descending order `v^{(s)}, …, v^{(1)}`),
   `twoBlockQtildeColPrinted` (verbatim printed ascending order on line 678), border helpers
   `{u,v,uv}BorderMatrix`, and the four alternating block matrices `twoBlockMatrix{EE,OE,EO,OO}`
   (`\label{pf1}`, repaired `\label{pf4}`, repaired `\label{pf4.2}`).
2. **Main Theorem `\label{thm4.3}` (`Theorem43`)**: `pfaffian_twoBlockMatrix{EE,OE,EO,OO}_eq`
   (and `_root_.Matrix.pfaffian` companions `twoBlockMatrix{EE,OE,EO,OO}_pfaffian_eq`) equating
   all four parity generating functions `twoBlockParityGF` (`κ ∈ {.ee, .oe, .eo, .oo}`) with
   the Pfaffians of the corresponding block matrices, plus the explicit `r = s = 2` expansion
   `twoBlockParityGF_ee_fin_two_eq` (lines 789–800).

Positive-weight planar grid witnesses and Section 4.1 errata counterexamples live in
`Papers.arxiv_2404_00281.TwoBlockWitnesses` and `Papers.arxiv_2404_00281.TwoBlockErrata`.
All declarations live strictly in `namespace Papers.arxiv_2404_00281` under standard Lean axioms.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

/-! ### 1. Section 4.1 Block Pfaffian Matrices -/

section TwoBlockMatrices

variable {V : Type*} [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic)
  {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
  {r s p q : ℕ} (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V)

/-- Top-left `r × r` block `Q = (Q_I(u^{(i)}, u^{(j)}))_{i,j}` (Section 4.1, line 667). -/
noncomputable def twoBlockQ : _root_.Matrix (Fin r) (Fin r) R :=
  _root_.Matrix.of fun i j ↦ intervalPathGF2 hD w I (u i) (u j)

theorem twoBlockQ_def :
    twoBlockQ hD w u I = _root_.Matrix.of fun i j ↦ intervalPathGF2 hD w I (u i) (u j) := by
  rfl

@[simp, grind =] theorem twoBlockQ_apply (i j : Fin r) :
    twoBlockQ hD w u I i j = intervalPathGF2 hD w I (u i) (u j) := by rfl

/-- `twoBlockQ` is alternating over any commutative ring. -/
theorem isAlternating_twoBlockQ : (twoBlockQ hD w u I).IsAlternating :=
  _root_.Matrix.isAlternating_iff.mpr
    ⟨_root_.Matrix.ext fun i j ↦ by simp [intervalPathGF2_swap hD w I (u j) (u i)],
     fun i ↦ by simp⟩

/-- Bottom-right `s × s` block `Q̃ = (Q̃_J(v^{(s+1-i)}, v^{(s+1-j)}))_{i,j}` (line 669). -/
noncomputable def twoBlockQtilde : _root_.Matrix (Fin s) (Fin s) R :=
  _root_.Matrix.of fun i j ↦ revIntervalPathGF2 hD w J (v i.rev) (v j.rev)

theorem twoBlockQtilde_def :
    twoBlockQtilde hD w v J =
      _root_.Matrix.of fun i j ↦ revIntervalPathGF2 hD w J (v i.rev) (v j.rev) := by rfl

@[simp, grind =] theorem twoBlockQtilde_apply (i j : Fin s) :
    twoBlockQtilde hD w v J i j = revIntervalPathGF2 hD w J (v i.rev) (v j.rev) := by rfl

/-- `twoBlockQtilde` is alternating over any commutative ring. -/
theorem isAlternating_twoBlockQtilde : (twoBlockQtilde hD w v J).IsAlternating :=
  _root_.Matrix.isAlternating_iff.mpr
    ⟨_root_.Matrix.ext fun i j ↦ by simp [revIntervalPathGF2_swap hD w J (v j.rev) (v i.rev)],
     fun i ↦ by simp⟩

@[simp] theorem twoBlockQtilde_elim0 :
    twoBlockQtilde hD w v (Fin.elim0 : Fin 0 → V) = 0 := by
  ext i j; simp [revIntervalPathGF2_def]

/-- Off-diagonal `r × s` block `H = (h(u^{(i)}, v^{(s+1-j)}))_{i,j}` (line 672). -/
noncomputable def twoBlockH : _root_.Matrix (Fin r) (Fin s) R :=
  _root_.Matrix.of fun i j ↦
    totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u i) (v j.rev)

theorem twoBlockH_def :
    twoBlockH hD w u v = _root_.Matrix.of fun i j ↦
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u i) (v j.rev) := by rfl

@[simp, grind =] theorem twoBlockH_apply (i : Fin r) (j : Fin s) :
    twoBlockH hD w u v i j =
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u i) (v j.rev) := by rfl

/-- Border column `Q_I = (Q_I(u^{(i)}))_{i}` (`r × 1`, line 676). -/
noncomputable def twoBlockQCol : _root_.Matrix (Fin r) (Fin 1) R :=
  _root_.Matrix.of fun i _ ↦ intervalPathGF1 hD w I (u i)

theorem twoBlockQCol_def :
    twoBlockQCol hD w u I = _root_.Matrix.of fun i _ ↦ intervalPathGF1 hD w I (u i) := by rfl

@[simp, grind =] theorem twoBlockQCol_apply (i : Fin r) (k : Fin 1) :
    twoBlockQCol hD w u I i k = intervalPathGF1 hD w I (u i) := by rfl

/-- Repaired descending border column `Q̃_J^{rev} = (Q̃_J(v^{(s+1-j)}))_{j}` (`s × 1`). -/
noncomputable def twoBlockQtildeCol : _root_.Matrix (Fin s) (Fin 1) R :=
  _root_.Matrix.of fun j _ ↦ revIntervalPathGF1 hD w J (v j.rev)

theorem twoBlockQtildeCol_def :
    twoBlockQtildeCol hD w v J = _root_.Matrix.of fun j _ ↦ revIntervalPathGF1 hD w J (v j.rev) :=
  by rfl

@[simp, grind =] theorem twoBlockQtildeCol_apply (j : Fin s) (k : Fin 1) :
    twoBlockQtildeCol hD w v J j k = revIntervalPathGF1 hD w J (v j.rev) := by rfl

/-- Verbatim printed (unreversed) column `(Q̃_J(v^{(j)}))_{j}` from line 678, for errata tests. -/
noncomputable def twoBlockQtildeColPrinted : _root_.Matrix (Fin s) (Fin 1) R :=
  _root_.Matrix.of fun j _ ↦ revIntervalPathGF1 hD w J (v j)

theorem twoBlockQtildeColPrinted_def :
    twoBlockQtildeColPrinted hD w v J =
      _root_.Matrix.of fun j _ ↦ revIntervalPathGF1 hD w J (v j) := by rfl

@[simp, grind =] theorem twoBlockQtildeColPrinted_apply (j : Fin s) (k : Fin 1) :
    twoBlockQtildeColPrinted hD w v J j k = revIntervalPathGF1 hD w J (v j) := by rfl

/-- Vertically border an `r × s` matrix `H` with a zero row `[H; 0] : Matrix (Fin (r+1)) (Fin s) R`.
-/
def uBorderMatrix {R : Type*} [Zero R] {r s : ℕ} (H : _root_.Matrix (Fin r) (Fin s) R) :
    _root_.Matrix (Fin (r + 1)) (Fin s) R :=
  _root_.Matrix.of fun i j ↦ Fin.lastCases 0 (fun i₀ ↦ H i₀ j) i

theorem uBorderMatrix_def {R : Type*} [Zero R] {r s : ℕ} (H : _root_.Matrix (Fin r) (Fin s) R) :
    uBorderMatrix H = _root_.Matrix.of fun i j ↦ Fin.lastCases 0 (fun i₀ ↦ H i₀ j) i := by rfl

@[simp, grind =] theorem uBorderMatrix_castSucc {R : Type*} [Zero R] {r s : ℕ}
    (H : _root_.Matrix (Fin r) (Fin s) R) (i : Fin r) (j : Fin s) :
    uBorderMatrix H i.castSucc j = H i j := by
  simp [uBorderMatrix_def]

@[simp, grind =] theorem uBorderMatrix_last {R : Type*} [Zero R] {r s : ℕ}
    (H : _root_.Matrix (Fin r) (Fin s) R) (j : Fin s) :
    uBorderMatrix H (Fin.last r) j = 0 := by
  simp [uBorderMatrix_def]

/-- Horizontally border an `r × s` matrix `H` with a zero column `[H, 0]`. -/
def vBorderMatrix {R : Type*} [Zero R] {r s : ℕ} (H : _root_.Matrix (Fin r) (Fin s) R) :
    _root_.Matrix (Fin r) (Fin (s + 1)) R :=
  _root_.Matrix.of fun i j ↦ Fin.lastCases 0 (fun j₀ ↦ H i j₀) j

theorem vBorderMatrix_def {R : Type*} [Zero R] {r s : ℕ} (H : _root_.Matrix (Fin r) (Fin s) R) :
    vBorderMatrix H = _root_.Matrix.of fun i j ↦ Fin.lastCases 0 (fun j₀ ↦ H i j₀) j := by rfl

@[simp, grind =] theorem vBorderMatrix_castSucc {R : Type*} [Zero R] {r s : ℕ}
    (H : _root_.Matrix (Fin r) (Fin s) R) (i : Fin r) (j : Fin s) :
    vBorderMatrix H i j.castSucc = H i j := by
  simp [vBorderMatrix_def]

@[simp, grind =] theorem vBorderMatrix_last {R : Type*} [Zero R] {r s : ℕ}
    (H : _root_.Matrix (Fin r) (Fin s) R) (i : Fin r) :
    vBorderMatrix H i (Fin.last s) = 0 := by
  simp [vBorderMatrix_def]

/-- Combined `((r + 1) × (s + 1))` border matrix `[[H, 0], [0, 0]]`. -/
def uvBorderMatrix {R : Type*} [Zero R] {r s : ℕ} (H : _root_.Matrix (Fin r) (Fin s) R) :
    _root_.Matrix (Fin (r + 1)) (Fin (s + 1)) R :=
  uBorderMatrix (vBorderMatrix H)

theorem uvBorderMatrix_def {R : Type*} [Zero R] {r s : ℕ} (H : _root_.Matrix (Fin r) (Fin s) R) :
    uvBorderMatrix H = uBorderMatrix (vBorderMatrix H) := by rfl

@[simp, grind =] theorem uvBorderMatrix_castSucc_castSucc {R : Type*} [Zero R] {r s : ℕ}
    (H : _root_.Matrix (Fin r) (Fin s) R) (i : Fin r) (j : Fin s) :
    uvBorderMatrix H i.castSucc j.castSucc = H i j := by
  simp [uvBorderMatrix_def]

@[simp, grind =] theorem uvBorderMatrix_castSucc_last {R : Type*} [Zero R] {r s : ℕ}
    (H : _root_.Matrix (Fin r) (Fin s) R) (i : Fin r) :
    uvBorderMatrix H i.castSucc (Fin.last s) = 0 := by
  simp [uvBorderMatrix_def]

@[simp, grind =] theorem uvBorderMatrix_last {R : Type*} [Zero R] {r s : ℕ}
    (H : _root_.Matrix (Fin r) (Fin s) R) (j : Fin (s + 1)) :
    uvBorderMatrix H (Fin.last r) j = 0 := by
  simp [uvBorderMatrix_def]

/-- `.ee` block matrix `[[Q, H], [-Hᵀ, Q̃]]` (`\label{pf1}`, lines 683–688). -/
noncomputable def twoBlockMatrixEE : _root_.Matrix (Fin (r + s)) (Fin (r + s)) R :=
  Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockH hD w u v) (twoBlockQtilde hD w v J)

theorem twoBlockMatrixEE_def :
    twoBlockMatrixEE hD w u v I J =
      Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockH hD w u v) (twoBlockQtilde hD w v J) := by
  rfl

/-- Alternating property of `twoBlockMatrixEE`. -/
theorem isAlternating_twoBlockMatrixEE : (twoBlockMatrixEE hD w u v I J).IsAlternating :=
  Matrix.IsAlternating.skewBlock (isAlternating_twoBlockQ hD w u I) _
    (isAlternating_twoBlockQtilde hD w v J)

/-- Repaired `.oe` block matrix `[[Q, Q_I, H], [-Q_Iᵀ, 0, 0], [-Hᵀ, 0, Q̃]]`. -/
noncomputable def twoBlockMatrixOE : _root_.Matrix (Fin ((r + 1) + s)) (Fin ((r + 1) + s)) R :=
  Matrix.skewBlock
    (Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0)
    (uBorderMatrix (twoBlockH hD w u v))
    (twoBlockQtilde hD w v J)

theorem twoBlockMatrixOE_def :
    twoBlockMatrixOE hD w u v I J = Matrix.skewBlock
      (Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0)
      (uBorderMatrix (twoBlockH hD w u v))
      (twoBlockQtilde hD w v J) := by rfl

/-- Alternating property of `twoBlockMatrixOE`. -/
theorem isAlternating_twoBlockMatrixOE : (twoBlockMatrixOE hD w u v I J).IsAlternating :=
  Matrix.IsAlternating.skewBlock
    (Matrix.IsAlternating.skewBlock (isAlternating_twoBlockQ hD w u I) _
      _root_.Matrix.isAlternating_zero)
    _ (isAlternating_twoBlockQtilde hD w v J)

/-- Repaired `.eo` block matrix `[[Q, H, 0], [-Hᵀ, Q̃, Q̃_J^{rev}], [0, -(Q̃_J^{rev})ᵀ, 0]]`. -/
noncomputable def twoBlockMatrixEO : _root_.Matrix (Fin (r + (s + 1))) (Fin (r + (s + 1))) R :=
  Matrix.skewBlock
    (twoBlockQ hD w u I)
    (vBorderMatrix (twoBlockH hD w u v))
    (Matrix.skewBlock (twoBlockQtilde hD w v J) (twoBlockQtildeCol hD w v J) 0)

theorem twoBlockMatrixEO_def :
    twoBlockMatrixEO hD w u v I J = Matrix.skewBlock
      (twoBlockQ hD w u I)
      (vBorderMatrix (twoBlockH hD w u v))
      (Matrix.skewBlock (twoBlockQtilde hD w v J) (twoBlockQtildeCol hD w v J) 0) := by rfl

/-- Alternating property of `twoBlockMatrixEO`. -/
theorem isAlternating_twoBlockMatrixEO : (twoBlockMatrixEO hD w u v I J).IsAlternating :=
  Matrix.IsAlternating.skewBlock (isAlternating_twoBlockQ hD w u I) _
    (Matrix.IsAlternating.skewBlock (isAlternating_twoBlockQtilde hD w v J) _
      _root_.Matrix.isAlternating_zero)

/-- Repaired `.oo` block matrix
`[[Q, Q_I, H, 0], [-Q_Iᵀ, 0, 0, 0], [-Hᵀ, 0, Q̃, Q̃_J^{rev}], [0, 0, -(Q̃_J^{rev})ᵀ, 0]]`. -/
noncomputable def twoBlockMatrixOO :
    _root_.Matrix (Fin ((r + 1) + (s + 1))) (Fin ((r + 1) + (s + 1))) R :=
  Matrix.skewBlock
    (Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0)
    (uvBorderMatrix (twoBlockH hD w u v))
    (Matrix.skewBlock (twoBlockQtilde hD w v J) (twoBlockQtildeCol hD w v J) 0)

theorem twoBlockMatrixOO_def :
    twoBlockMatrixOO hD w u v I J = Matrix.skewBlock
      (Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0)
      (uvBorderMatrix (twoBlockH hD w u v))
      (Matrix.skewBlock (twoBlockQtilde hD w v J) (twoBlockQtildeCol hD w v J) 0) := by rfl

/-- Alternating property of `twoBlockMatrixOO`. -/
theorem isAlternating_twoBlockMatrixOO : (twoBlockMatrixOO hD w u v I J).IsAlternating :=
  Matrix.IsAlternating.skewBlock
    (Matrix.IsAlternating.skewBlock (isAlternating_twoBlockQ hD w u I) _
      _root_.Matrix.isAlternating_zero)
    _ (Matrix.IsAlternating.skewBlock (isAlternating_twoBlockQtilde hD w v J) _
      _root_.Matrix.isAlternating_zero)

end TwoBlockMatrices

/-! ### 2. Main Theorem `\label{thm4.3}` and `r = s = 2` Example -/

section Theorem43

variable {V : Type*} [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic)
  {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
  {r s p q : ℕ} (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V)

/-- Entrywise identification of `twoBlockMatrixEE` with the `m = 1, n = 1` `blockPfaffianMatrix`.
-/
theorem twoBlockMatrixEE_submatrix_eq_blockPfaffianMatrix {M : ℕ} (heven : r + s = 2 * M) :
    (twoBlockMatrixEE hD w u v I J).submatrix (finCongr heven.symm) (finCongr heven.symm) =
      blockPfaffianMatrix hD w (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v)
        (fun _ : Fin 1 ↦ I) (fun _ : Fin 1 ↦ J) (by simpa using heven) := by
  let heven1 : ∑ _ : Fin 1, r + ∑ _ : Fin 1, s = 2 * M := by simpa using heven
  let e := pfaffianIdxEquiv (fun _ : Fin 1 ↦ r) (fun _ : Fin 1 ↦ s) heven1
  have hfc_inl (i : Fin r) : finCongr heven.symm (e (.inl ⟨0, i⟩)) = Fin.castAdd s i := by
    apply Fin.ext; simp [e]
  have hfc_inr (j : Fin s) : finCongr heven.symm (e (.inr ⟨0, j⟩)) = Fin.natAdd r j.rev := by
    apply Fin.ext; simp [e]
  ext x y
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  rcases a with ⟨k₁, i₁⟩ | ⟨l₁, j₁⟩ <;> rcases b with ⟨k₂, i₂⟩ | ⟨l₂, j₂⟩
  · obtain rfl : k₁ = 0 := Subsingleton.elim k₁ 0
    obtain rfl : k₂ = 0 := Subsingleton.elim k₂ 0
    dsimp only [_root_.Matrix.submatrix_apply, twoBlockMatrixEE]
    rw [hfc_inl, hfc_inl, Matrix.skewBlock_castAdd_castAdd, twoBlockQ_apply]
    simp [e]
  · obtain rfl : k₁ = 0 := Subsingleton.elim k₁ 0
    obtain rfl : l₂ = 0 := Subsingleton.elim l₂ 0
    dsimp only [_root_.Matrix.submatrix_apply, twoBlockMatrixEE]
    rw [hfc_inl, hfc_inr, Matrix.skewBlock_castAdd_natAdd, twoBlockH_apply, Fin.rev_rev]
    simp [e]
  · obtain rfl : l₁ = 0 := Subsingleton.elim l₁ 0
    obtain rfl : k₂ = 0 := Subsingleton.elim k₂ 0
    dsimp only [_root_.Matrix.submatrix_apply, twoBlockMatrixEE]
    rw [hfc_inr, hfc_inl, Matrix.skewBlock_natAdd_castAdd, twoBlockH_apply, Fin.rev_rev]
    simp [e]
  · obtain rfl : l₁ = 0 := Subsingleton.elim l₁ 0
    obtain rfl : l₂ = 0 := Subsingleton.elim l₂ 0
    dsimp only [_root_.Matrix.submatrix_apply, twoBlockMatrixEE]
    rw [hfc_inr, hfc_inr, Matrix.skewBlock_natAdd_natAdd, twoBlockQtilde_apply,
      Fin.rev_rev, Fin.rev_rev]
    simp [e]

/-- **Theorem `\label{thm4.3}`, formula `\label{pf1}` (`.ee` parity class, bundled).** -/
theorem pfaffian_twoBlockMatrixEE_eq {u : Fin r → V} {v : Fin s → V} {I : Fin p → V}
    {J : Fin q → V} (hcomp : IsTwoBlockDCompatible D u v I J)
    (hsep : IsTwoBlockDSeparated D u v I J) {M : ℕ} (heven : r + s = 2 * M) :
    ((isAlternating_twoBlockMatrixEE hD w u v I J).submatrix (finCongr heven.symm)).pfaffian =
      twoBlockParityGF hD w u v I J .ee := by
  have heq := twoBlockMatrixEE_submatrix_eq_blockPfaffianMatrix hD w u v I J heven
  rw [_root_.Matrix.IsAlternating.pfaffian_eq_of_eq _
      (isAlternating_blockPfaffianMatrix hD w _ _ _ _ _) rfl
      (fun i j ↦ congrFun (congrFun heq i) j),
    PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
      (isAlternating_blockPfaffianMatrix hD w _ _ _ _ _),
    pfaffian_blockPfaffianMatrix_twoBlock_eq_ee hD w hcomp hsep]

/-- **Theorem `\label{thm4.3}`, formula `\label{pf1}`
(`.ee` parity class, `_root_.Matrix.pfaffian`).** -/
theorem twoBlockMatrixEE_pfaffian_eq {u : Fin r → V} {v : Fin s → V} {I : Fin p → V}
    {J : Fin q → V} (hcomp : IsTwoBlockDCompatible D u v I J)
    (hsep : IsTwoBlockDSeparated D u v I J) {M : ℕ} (heven : r + s = 2 * M) :
    ((twoBlockMatrixEE hD w u v I J).submatrix (finCongr heven.symm)
        (finCongr heven.symm)).pfaffian =
      twoBlockParityGF hD w u v I J .ee := by
  rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
      ((isAlternating_twoBlockMatrixEE hD w u v I J).submatrix (finCongr heven.symm))]
  exact pfaffian_twoBlockMatrixEE_eq hD w hcomp hsep heven

private lemma twoBlockQ_uAug_eq :
    twoBlockQ (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (uAugU u) (uAugI I) =
      Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0 := by
  ext i j; rw [twoBlockQ_apply]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      rw [uAugU_last, intervalPathGF2_self,
        show Fin.last r = Fin.natAdd r 0 from Fin.ext (by simp),
        Matrix.skewBlock_natAdd_natAdd]; rfl
    | cast j₀ =>
      rw [uAugU_last, uAugU_castSucc, intervalPathGF2_uAug_none_some,
        show Fin.last r = Fin.natAdd r 0 from Fin.ext (by simp),
        show j₀.castSucc = Fin.castAdd 1 j₀ from rfl, Matrix.skewBlock_natAdd_castAdd,
        twoBlockQCol_apply]
  | cast i₀ =>
    induction j using Fin.lastCases with
    | last =>
      rw [uAugU_castSucc, uAugU_last, intervalPathGF2_uAug_some_none,
        show Fin.last r = Fin.natAdd r 0 from Fin.ext (by simp),
        show i₀.castSucc = Fin.castAdd 1 i₀ from rfl, Matrix.skewBlock_castAdd_natAdd,
        twoBlockQCol_apply]
    | cast j₀ =>
      rw [uAugU_castSucc, uAugU_castSucc, intervalPathGF2_uAug_some_some,
        show i₀.castSucc = Fin.castAdd 1 i₀ from rfl,
        show j₀.castSucc = Fin.castAdd 1 j₀ from rfl, Matrix.skewBlock_castAdd_castAdd,
        twoBlockQ_apply]

private lemma twoBlockQtilde_vAug_eq :
    twoBlockQtilde (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (vAugV v) (vAugJ J) =
      Matrix.skewBlock (twoBlockQtilde hD w v J) (twoBlockQtildeCol hD w v J) 0 := by
  ext i j; rw [twoBlockQtilde_apply]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.rev_last, vAugV_zero, revIntervalPathGF2_self,
        show Fin.last s = Fin.natAdd s 0 from Fin.ext (by simp),
        Matrix.skewBlock_natAdd_natAdd]; rfl
    | cast j₀ =>
      rw [Fin.rev_last, Fin.rev_castSucc, vAugV_zero, vAugV_succ,
        revIntervalPathGF2_vAug_none_some,
        show Fin.last s = Fin.natAdd s 0 from Fin.ext (by simp),
        show j₀.castSucc = Fin.castAdd 1 j₀ from rfl, Matrix.skewBlock_natAdd_castAdd,
        twoBlockQtildeCol_apply]
  | cast i₀ =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.rev_castSucc, Fin.rev_last, vAugV_succ, vAugV_zero,
        revIntervalPathGF2_vAug_some_none,
        show Fin.last s = Fin.natAdd s 0 from Fin.ext (by simp),
        show i₀.castSucc = Fin.castAdd 1 i₀ from rfl, Matrix.skewBlock_castAdd_natAdd,
        twoBlockQtildeCol_apply]
    | cast j₀ =>
      rw [Fin.rev_castSucc, Fin.rev_castSucc, vAugV_succ, vAugV_succ,
        revIntervalPathGF2_vAug_some_some, show i₀.castSucc = Fin.castAdd 1 i₀ from rfl,
        show j₀.castSucc = Fin.castAdd 1 j₀ from rfl, Matrix.skewBlock_castAdd_castAdd,
        twoBlockQtilde_apply]

/-- `twoBlockMatrixEE` of the `u`-augmented digraph equals `twoBlockMatrixOE`. -/
theorem twoBlockMatrixEE_uAug_eq_twoBlockMatrixOE :
    twoBlockMatrixEE (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (uAugU u) (Option.some ∘ v)
        (uAugI I) (Option.some ∘ J) =
      twoBlockMatrixOE hD w u v I J := by
  rw [twoBlockMatrixEE_def, twoBlockMatrixOE_def]
  have hQ := twoBlockQ_uAug_eq hD w u I
  have hH : twoBlockH (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (uAugU u) (Option.some ∘ v) =
      uBorderMatrix (twoBlockH hD w u v) := by
    ext i j; rw [twoBlockH_apply]
    induction i using Fin.lastCases with
    | last => simp [uAugU_last]
    | cast i₀ => simp [uAugU_castSucc]
  have hQt : twoBlockQtilde (auxDigraph_isAcyclic hD) (auxEdgeWeight w)
      (Option.some ∘ v) (Option.some ∘ J) = twoBlockQtilde hD w v J := by
    ext i j; rw [twoBlockQtilde_apply, twoBlockQtilde_apply]
    exact revIntervalPathGF2_some hD w J (v i.rev) (v j.rev)
  rw [hQ, hH, hQt]

/-- **Theorem `\label{thm4.3}`, repaired `\label{pf4}` (`.oe` parity class, bundled).** -/
theorem pfaffian_twoBlockMatrixOE_eq {u : Fin r → V} {v : Fin s → V} {I : Fin p → V}
    {J : Fin q → V} (hcomp : IsTwoBlockDCompatible D u v I J)
    (hsep : IsTwoBlockDSeparated D u v I J) {M : ℕ} (heven : (r + 1) + s = 2 * M) :
    ((isAlternating_twoBlockMatrixOE hD w u v I J).submatrix (finCongr heven.symm)).pfaffian =
      twoBlockParityGF hD w u v I J .oe := by
  have heq := twoBlockMatrixEE_uAug_eq_twoBlockMatrixOE hD w u v I J
  rw [_root_.Matrix.IsAlternating.pfaffian_eq_of_eq _
      ((isAlternating_twoBlockMatrixEE (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (uAugU u)
        (Option.some ∘ v) (uAugI I) (Option.some ∘ J)).submatrix (finCongr heven.symm))
      rfl (fun i j ↦ by simp [heq]),
    pfaffian_twoBlockMatrixEE_eq (auxDigraph_isAcyclic hD) (auxEdgeWeight w)
      (isTwoBlockDCompatible_uAug hcomp) (isTwoBlockDSeparated_uAug hsep) heven,
    twoBlockParityGF_uAug_ee_eq_oe hD w u v I J]

/-- **Theorem `\label{thm4.3}`, repaired `\label{pf4}`
(`.oe` parity class, `_root_.Matrix.pfaffian`).** -/
theorem twoBlockMatrixOE_pfaffian_eq {u : Fin r → V} {v : Fin s → V} {I : Fin p → V}
    {J : Fin q → V} (hcomp : IsTwoBlockDCompatible D u v I J)
    (hsep : IsTwoBlockDSeparated D u v I J) {M : ℕ} (heven : (r + 1) + s = 2 * M) :
    ((twoBlockMatrixOE hD w u v I J).submatrix (finCongr heven.symm)
        (finCongr heven.symm)).pfaffian =
      twoBlockParityGF hD w u v I J .oe := by
  rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
      ((isAlternating_twoBlockMatrixOE hD w u v I J).submatrix (finCongr heven.symm))]
  exact pfaffian_twoBlockMatrixOE_eq hD w hcomp hsep heven

/-- `twoBlockMatrixEE` of the `v`-augmented digraph equals `twoBlockMatrixEO`. -/
theorem twoBlockMatrixEE_vAug_eq_twoBlockMatrixEO :
    twoBlockMatrixEE (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (Option.some ∘ u) (vAugV v)
        (Option.some ∘ I) (vAugJ J) =
      twoBlockMatrixEO hD w u v I J := by
  rw [twoBlockMatrixEE_def, twoBlockMatrixEO_def]
  have hQ : twoBlockQ (auxDigraph_isAcyclic hD) (auxEdgeWeight w)
      (Option.some ∘ u) (Option.some ∘ I) = twoBlockQ hD w u I := by
    ext i j; rw [twoBlockQ_apply, twoBlockQ_apply]
    exact intervalPathGF2_some hD w I (u i) (u j)
  have hH : twoBlockH (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (Option.some ∘ u) (vAugV v) =
      vBorderMatrix (twoBlockH hD w u v) := by
    ext i j; rw [twoBlockH_apply]
    induction j using Fin.lastCases with
    | last => simp [Fin.rev_last]
    | cast j₀ => simp [Fin.rev_castSucc]
  rw [hQ, hH, twoBlockQtilde_vAug_eq]

/-- **Theorem `\label{thm4.3}`, formula `\label{pf3}` (`.eo` parity class, bundled).** -/
theorem pfaffian_twoBlockMatrixEO_eq {u : Fin r → V} {v : Fin s → V} {I : Fin p → V}
    {J : Fin q → V} (hcomp : IsTwoBlockDCompatible D u v I J)
    (hsep : IsTwoBlockDSeparated D u v I J) {M : ℕ} (heven : r + (s + 1) = 2 * M) :
    ((isAlternating_twoBlockMatrixEO hD w u v I J).submatrix (finCongr heven.symm)).pfaffian =
      twoBlockParityGF hD w u v I J .eo := by
  have heq := twoBlockMatrixEE_vAug_eq_twoBlockMatrixEO hD w u v I J
  rw [_root_.Matrix.IsAlternating.pfaffian_eq_of_eq _
      ((isAlternating_twoBlockMatrixEE (auxDigraph_isAcyclic hD) (auxEdgeWeight w)
        (Option.some ∘ u) (vAugV v) (Option.some ∘ I) (vAugJ J)).submatrix (finCongr heven.symm))
      rfl (fun i j ↦ by simp [heq]),
    pfaffian_twoBlockMatrixEE_eq (auxDigraph_isAcyclic hD) (auxEdgeWeight w)
      (isTwoBlockDCompatible_vAug hcomp) (isTwoBlockDSeparated_vAug hsep) heven,
    twoBlockParityGF_vAug_ee_eq_eo hD w u v I J]

/-- **Theorem `\label{thm4.3}`, formula `\label{pf3}`
(`.eo` parity class, `_root_.Matrix.pfaffian`).** -/
theorem twoBlockMatrixEO_pfaffian_eq {u : Fin r → V} {v : Fin s → V} {I : Fin p → V}
    {J : Fin q → V} (hcomp : IsTwoBlockDCompatible D u v I J)
    (hsep : IsTwoBlockDSeparated D u v I J) {M : ℕ} (heven : r + (s + 1) = 2 * M) :
    ((twoBlockMatrixEO hD w u v I J).submatrix (finCongr heven.symm)
        (finCongr heven.symm)).pfaffian =
      twoBlockParityGF hD w u v I J .eo := by
  rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
      ((isAlternating_twoBlockMatrixEO hD w u v I J).submatrix (finCongr heven.symm))]
  exact pfaffian_twoBlockMatrixEO_eq hD w hcomp hsep heven

/-- `twoBlockMatrixEE` of the double `(u, v)`-augmented digraph equals `twoBlockMatrixOO`. -/
theorem twoBlockMatrixEE_uvAug_eq_twoBlockMatrixOO :
    twoBlockMatrixEE (auxDigraph_isAcyclic (auxDigraph_isAcyclic hD))
        (auxEdgeWeight (auxEdgeWeight w))
        (Option.some ∘ uAugU u) (vAugV (Option.some ∘ v))
        (Option.some ∘ uAugI I) (vAugJ (Option.some ∘ J)) =
      twoBlockMatrixOO hD w u v I J := by
  rw [twoBlockMatrixEE_def, twoBlockMatrixOO_def]
  have hQ : twoBlockQ (auxDigraph_isAcyclic (auxDigraph_isAcyclic hD))
      (auxEdgeWeight (auxEdgeWeight w)) (Option.some ∘ uAugU u) (Option.some ∘ uAugI I) =
      Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0 := by
    rw [← twoBlockQ_uAug_eq hD w u I]; ext i j; rw [twoBlockQ_apply, twoBlockQ_apply]
    exact intervalPathGF2_some (auxDigraph_isAcyclic hD) (auxEdgeWeight w) (uAugI I)
      (uAugU u i) (uAugU u j)
  have hQt_sub : twoBlockQtilde (auxDigraph_isAcyclic hD) (auxEdgeWeight w)
      (Option.some ∘ v) (Option.some ∘ J) = twoBlockQtilde hD w v J := by
    ext i j; rw [twoBlockQtilde_apply, twoBlockQtilde_apply]
    exact revIntervalPathGF2_some hD w J (v i.rev) (v j.rev)
  have hQtCol_sub : twoBlockQtildeCol (auxDigraph_isAcyclic hD) (auxEdgeWeight w)
      (Option.some ∘ v) (Option.some ∘ J) = twoBlockQtildeCol hD w v J := by
    ext j k; simp [revIntervalPathGF1_def]
  have hQt : twoBlockQtilde (auxDigraph_isAcyclic (auxDigraph_isAcyclic hD))
      (auxEdgeWeight (auxEdgeWeight w)) (vAugV (Option.some ∘ v)) (vAugJ (Option.some ∘ J)) =
      Matrix.skewBlock (twoBlockQtilde hD w v J) (twoBlockQtildeCol hD w v J) 0 := by
    rw [twoBlockQtilde_vAug_eq (auxDigraph_isAcyclic hD) (auxEdgeWeight w)
      (Option.some ∘ v) (Option.some ∘ J), hQt_sub, hQtCol_sub]
  have hH : twoBlockH (auxDigraph_isAcyclic (auxDigraph_isAcyclic hD))
      (auxEdgeWeight (auxEdgeWeight w)) (Option.some ∘ uAugU u) (vAugV (Option.some ∘ v)) =
      uvBorderMatrix (twoBlockH hD w u v) := by
    ext i j; rw [twoBlockH_apply]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [uAugU_last, Fin.rev_last]
      | cast j₀ => simp [uAugU_last, Fin.rev_castSucc]
    | cast i₀ =>
      induction j using Fin.lastCases with
      | last => simp [uAugU_castSucc, Fin.rev_last]
      | cast j₀ => simp [uAugU_castSucc, Fin.rev_castSucc]
  rw [hQ, hH, hQt]

/-- **Theorem `\label{thm4.3}`, formula `\label{pf4.2}` (`.oo` parity class, bundled).** -/
theorem pfaffian_twoBlockMatrixOO_eq {u : Fin r → V} {v : Fin s → V} {I : Fin p → V}
    {J : Fin q → V} (hcomp : IsTwoBlockDCompatible D u v I J)
    (hsep : IsTwoBlockDSeparated D u v I J) {M : ℕ} (heven : (r + 1) + (s + 1) = 2 * M) :
    ((isAlternating_twoBlockMatrixOO hD w u v I J).submatrix (finCongr heven.symm)).pfaffian =
      twoBlockParityGF hD w u v I J .oo := by
  have heq := twoBlockMatrixEE_uvAug_eq_twoBlockMatrixOO hD w u v I J
  rw [_root_.Matrix.IsAlternating.pfaffian_eq_of_eq _
      ((isAlternating_twoBlockMatrixEE (auxDigraph_isAcyclic (auxDigraph_isAcyclic hD))
        (auxEdgeWeight (auxEdgeWeight w)) (Option.some ∘ uAugU u)
        (vAugV (Option.some ∘ v)) (Option.some ∘ uAugI I)
        (vAugJ (Option.some ∘ J))).submatrix (finCongr heven.symm))
      rfl (fun i j ↦ by simp [heq]),
    pfaffian_twoBlockMatrixEE_eq (auxDigraph_isAcyclic (auxDigraph_isAcyclic hD))
      (auxEdgeWeight (auxEdgeWeight w))
      (isTwoBlockDCompatible_vAug (isTwoBlockDCompatible_uAug hcomp))
      (isTwoBlockDSeparated_vAug (isTwoBlockDSeparated_uAug hsep)) heven,
    twoBlockParityGF_vAug_ee_eq_eo (auxDigraph_isAcyclic hD) (auxEdgeWeight w)
      (uAugU u) (Option.some ∘ v) (uAugI I) (Option.some ∘ J),
    twoBlockParityGF_uAug_eo_eq_oo hD w u v I J]

/-- **Theorem `\label{thm4.3}`, formula `\label{pf4.2}`
(`.oo` parity class, `_root_.Matrix.pfaffian`).** -/
theorem twoBlockMatrixOO_pfaffian_eq {u : Fin r → V} {v : Fin s → V} {I : Fin p → V}
    {J : Fin q → V} (hcomp : IsTwoBlockDCompatible D u v I J)
    (hsep : IsTwoBlockDSeparated D u v I J) {M : ℕ} (heven : (r + 1) + (s + 1) = 2 * M) :
    ((twoBlockMatrixOO hD w u v I J).submatrix (finCongr heven.symm)
        (finCongr heven.symm)).pfaffian =
      twoBlockParityGF hD w u v I J .oo := by
  rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
      ((isAlternating_twoBlockMatrixOO hD w u v I J).submatrix (finCongr heven.symm))]
  exact pfaffian_twoBlockMatrixOO_eq hD w hcomp hsep heven

/-- **Explicit `r = s = 2` expansion (Section 4.1, lines 789–800):**
`twoBlockParityGF` in `.ee` equals
`Q_I(u₀, u₁) * Q̃_J(v₁, v₀) - h(u₀, v₁) * h(u₁, v₀) + h(u₀, v₀) * h(u₁, v₁)`. -/
theorem twoBlockParityGF_ee_fin_two_eq {u v : Fin 2 → V} {I : Fin p → V} {J : Fin q → V}
    (hcomp : IsTwoBlockDCompatible D u v I J) (hsep : IsTwoBlockDSeparated D u v I J) :
    twoBlockParityGF hD w u v I J .ee =
      intervalPathGF2 hD w I (u 0) (u 1) * revIntervalPathGF2 hD w J (v 1) (v 0) -
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u 0) (v 1) *
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u 1) (v 0) +
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u 0) (v 0) *
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u 1) (v 1) := by
  let heven : 2 + 2 = 2 * 2 := rfl
  rw [← pfaffian_twoBlockMatrixEE_eq hD w hcomp hsep heven,
    _root_.Matrix.IsAlternating.pfaffian_two]
  dsimp only [_root_.Matrix.submatrix_apply, twoBlockMatrixEE]
  rw [show finCongr heven.symm 0 = Fin.castAdd 2 0 from Fin.ext rfl,
    show finCongr heven.symm 1 = Fin.castAdd 2 1 from Fin.ext rfl,
    show finCongr heven.symm 2 = Fin.natAdd 2 0 from Fin.ext rfl,
    show finCongr heven.symm 3 = Fin.natAdd 2 1 from Fin.ext rfl]
  simp only [Matrix.skewBlock_castAdd_castAdd, Matrix.skewBlock_natAdd_natAdd,
    Matrix.skewBlock_castAdd_natAdd, twoBlockQ_apply, twoBlockH_apply, twoBlockQtilde_apply,
    show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl]

end Theorem43

end PathPfaffians
end Papers.arxiv_2404_00281
