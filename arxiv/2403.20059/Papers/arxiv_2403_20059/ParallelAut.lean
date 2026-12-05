module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Roberto Civino, Riccardo
   Invernizzi, "Optimal s-boxes against alternative operations and linear propagation",
   arXiv:2403.20059 (v1), https://arxiv.org/abs/2403.20059, DOI:
   https://doi.org/10.1016/j.disc.2025.114870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20059.AltOperation
public import Papers.arxiv_2403_20059.DefiningMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Automorphism Group $H_\circ$ of Parallel Alternative Operations

This module formalizes Section 2 (`sec2_parall.tex`, up to `rmk:una_sola_somma`) of
Calderini, Civino, and Invernizzi (*Optimal s-boxes against alternative operations and linear
propagation*, `arXiv:2403.20059v1`):

1. **Single-block characterization (`thm:caratt_ho_semplice`)**: `singleBlockMatrix` and
   `thm_caratt_ho_semplice` characterizing $H_{\circ_j} \le \mathrm{GL}(\mathbb{F}_2^s, +)$ when
   $d = \dim(W_{\circ_j}) = s - 2$ via upper-triangular block matrices `[[A, B], [0, D]]` with
   `A ∈ GL(2, 𝔽_2)`, `D ∈ GL(d, 𝔽_2)`, and `b D = b`.
2. **Parallel alternative operations**: `IsParallelAltOpWith`, `IsParallelAltOp`,
   `parallelAltTrans`, and `parallelAltSubgroup` on `Fin b → Vec s`.
3. **Conjugation theorems (`thm:coniugio_n2`, `thm:coniugio_parallelo`, `rmk:una_sola_somma`)**:
   `thm_coniugio_n2` proving $\mathrm{GL}(s, \mathbb{F}_2)$-conjugacy of any two operations on
   $\mathbb{F}_2^s$ with $\dim(W_\circ) = s - 2$, its blockwise extension `thm_coniugio_parallelo`,
   and `rmk_una_sola_somma` reducing $H_\circ$ up to conjugation to a uniform parallel operation.

The multi-block characterization (`thm:caratt_h0_msomme`) is formalized in
`Papers.arxiv-2403.20059.ParallelAutMultiBlock`.

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped Affine Matrix

namespace Papers.arxiv_2403_20059

section Helpers

private lemma zmod2_add_self'' {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [h1, zero_smul]

private lemma zmod2_cases' (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma det_eq_one_of_isUnit_zmod2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (ZMod 2)} (hM : IsUnit M) : M.det = 1 := by
  rcases (Matrix.isUnit_iff_isUnit_det M).mp hM with ⟨u, hu⟩
  rcases zmod2_cases' u.val with h | h
  · exact absurd h u.ne_zero
  · rw [← hu, h]

private def det2 (u v : Vec 2) : ZMod 2 :=
  u 0 * v 1 + u 1 * v 0

private lemma det2_vecMul (u v : Vec 2) (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    det2 (Matrix.vecMul u A) (Matrix.vecMul v A) = A.det * det2 u v := by
  dsimp [det2]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two, sub_eq_add_neg]
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hneg : -(A 0 1 * A 1 0) = A 0 1 * A 1 0 := CharTwo.neg_eq _
  rw [hneg]
  calc (u 0 * A 0 0 + u 1 * A 1 0) * (v 0 * A 0 1 + v 1 * A 1 1) +
        (u 0 * A 0 1 + u 1 * A 1 1) * (v 0 * A 0 0 + v 1 * A 1 0)
      = (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (u 0 * v 1 + u 1 * v 0) +
          2 * (u 0 * v 0 * A 0 0 * A 0 1 + u 1 * v 1 * A 1 0 * A 1 1) := by ring
    _ = (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (u 0 * v 1 + u 1 * v 0) := by
          rw [htwo, zero_mul, add_zero]

private lemma sum_fin_split2 {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2) (f : Fin s → ZMod 2) :
    ∑ k : Fin s, f k =
      (∑ a : Fin 2, f ⟨a.val, by omega⟩) +
      (∑ b : Fin d, f ⟨2 + b.val, by omega⟩) := by
  let e : Fin 2 ⊕ Fin d ≃ Fin s :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + d = s))
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]; rfl

end Helpers

/-! ### Single-Block Characterization `thm:caratt_ho_semplice` (`sec2_parall.tex` L79–94) -/

section SingleBlockAut

/-- Upper-triangular block matrix `[[A, B], [0_{d,2}, D]]` of size `s × s` where `s = 2 + d`. -/
def singleBlockMatrix {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (A : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (B : Matrix (Fin 2) (Fin d) (ZMod 2))
    (D : Matrix (Fin d) (Fin d) (ZMod 2)) : Matrix (Fin s) (Fin s) (ZMod 2) :=
  Matrix.of fun i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
    else
      if hj : j.val < 2 then 0
      else D ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

theorem singleBlockMatrix_def {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (A : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (B : Matrix (Fin 2) (Fin d) (ZMod 2))
    (D : Matrix (Fin d) (Fin d) (ZMod 2)) :
    singleBlockMatrix hs hd A B D = Matrix.of fun i j ↦
      if hi : i.val < 2 then
        if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else B ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
      else
        if hj : j.val < 2 then 0
        else D ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ := by
  rw [singleBlockMatrix]

@[simp]
theorem singleBlockMatrix_apply {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (A : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (B : Matrix (Fin 2) (Fin d) (ZMod 2))
    (D : Matrix (Fin d) (Fin d) (ZMod 2)) (i j : Fin s) :
    singleBlockMatrix hs hd A B D i j =
      if hi : i.val < 2 then
        if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else B ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
      else
        if hj : j.val < 2 then 0
        else D ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ := by
  rw [singleBlockMatrix_def, Matrix.of_apply]

theorem vecMul_singleBlockMatrix_lt {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (A : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (B : Matrix (Fin 2) (Fin d) (ZMod 2))
    (D : Matrix (Fin d) (Fin d) (ZMod 2)) (v : Vec s) (c : Fin 2) :
    Matrix.vecMul v (singleBlockMatrix hs hd A B D) ⟨c.val, by omega⟩ =
      ∑ a : Fin 2, v ⟨a.val, by omega⟩ * A a c := by
  simp only [Matrix.vecMul, dotProduct]
  rw [sum_fin_split2 hs hd]
  have hc : (⟨c.val, by omega⟩ : Fin s).val < 2 := c.isLt
  have h1 : ∑ a : Fin 2,
      v ⟨a.val, by omega⟩ * singleBlockMatrix hs hd A B D ⟨a.val, by omega⟩ ⟨c.val, by omega⟩ =
      ∑ a : Fin 2, v ⟨a.val, by omega⟩ * A a c := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [singleBlockMatrix_apply, a.isLt, hc]
  have h2 : ∑ b : Fin d,
      v ⟨2 + b.val, by omega⟩ *
        singleBlockMatrix hs hd A B D ⟨2 + b.val, by omega⟩ ⟨c.val, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hb : ¬ (2 + b.val < 2) := by omega
    simp [singleBlockMatrix_apply, hb, hc]
  rw [h1, h2, add_zero]

theorem vecMul_singleBlockMatrix_tail {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (A : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (B : Matrix (Fin 2) (Fin d) (ZMod 2))
    (D : Matrix (Fin d) (Fin d) (ZMod 2)) (v : Vec s) (k : Fin d) :
    Matrix.vecMul v (singleBlockMatrix hs hd A B D) ⟨2 + k.val, by omega⟩ =
      (∑ a : Fin 2, v ⟨a.val, by omega⟩ * B a k) +
      Matrix.vecMul (tailVec (by omega : d ≤ s) v) D k := by
  simp only [Matrix.vecMul, dotProduct, tailVec_apply]
  rw [sum_fin_split2 hs hd]
  have hk : ¬ (2 + k.val < 2) := by omega
  have hsub : 2 + k.val - 2 = k.val := by omega
  have h1 : ∑ a : Fin 2,
      v ⟨a.val, by omega⟩ * singleBlockMatrix hs hd A B D ⟨a.val, by omega⟩ ⟨2 + k.val, by omega⟩ =
      ∑ a : Fin 2, v ⟨a.val, by omega⟩ * B a k := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [singleBlockMatrix_apply, a.isLt, hk, hsub]
  have h2 : ∑ b : Fin d,
      v ⟨2 + b.val, by omega⟩ *
        singleBlockMatrix hs hd A B D ⟨2 + b.val, by omega⟩ ⟨2 + k.val, by omega⟩ =
      ∑ b : Fin d, v ⟨s - d + b.val, by omega⟩ * D b k := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb : ¬ (s - d + b.val < 2) := by omega
    have hsub_b : s - d + b.val - 2 = b.val := by omega
    have hidx : (⟨2 + b.val, by omega⟩ : Fin s) = ⟨s - d + b.val, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx]
    simp [singleBlockMatrix_apply, hb, hk, hsub, hsub_b]
  rw [h1, h2]

theorem singleBlockMatrix_mul {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (B₁ B₂ : Matrix (Fin 2) (Fin d) (ZMod 2))
    (D₁ D₂ : Matrix (Fin d) (Fin d) (ZMod 2)) :
    singleBlockMatrix hs hd A₁ B₁ D₁ * singleBlockMatrix hs hd A₂ B₂ D₂ =
      singleBlockMatrix hs hd (A₁ * A₂) (A₁ * B₂ + B₁ * D₂) (D₁ * D₂) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_split2 hs hd]
  simp only [singleBlockMatrix_apply, Matrix.mul_apply, Matrix.add_apply]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
    simp only [hi, hj, ↓reduceDIte]
  · rw [Finset.sum_eq_zero (s := Finset.univ) fun (b : Fin d) _ ↦ by
        have hb : ¬ (2 + b.val < 2) := by omega
        simp only [hb, ↓reduceDIte, mul_zero], add_zero]
    exact Finset.sum_congr rfl fun (a : Fin 2) _ ↦ by
      have ha := a.isLt; simp only [ha, ↓reduceDIte]
  · refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun (a : Fin 2) _ ↦ by have ha := a.isLt; simp only [ha, ↓reduceDIte])
      (Finset.sum_congr rfl fun (b : Fin d) _ ↦ ?_)
    have hb : ¬ (2 + b.val < 2) := by omega
    simp only [hb, ↓reduceDIte, Nat.add_sub_cancel_left]
  · rw [Finset.sum_eq_zero (s := Finset.univ) fun (a : Fin 2) _ ↦ by
        have ha := a.isLt; simp only [ha, ↓reduceDIte, zero_mul],
      Finset.sum_eq_zero (s := Finset.univ) fun (b : Fin d) _ ↦ by
        have hb : ¬ (2 + b.val < 2) := by omega
        simp only [hb, ↓reduceDIte, mul_zero], add_zero]
  · rw [Finset.sum_eq_zero (s := Finset.univ) fun (a : Fin 2) _ ↦ by
        have ha := a.isLt; simp only [ha, ↓reduceDIte, zero_mul],
      zero_add]
    refine Finset.sum_congr rfl fun (b : Fin d) _ ↦ ?_
    have hb : ¬ (2 + b.val < 2) := by omega
    simp only [hb, ↓reduceDIte, Nat.add_sub_cancel_left]

@[simp]
theorem singleBlockMatrix_one {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2) :
    singleBlockMatrix hs hd (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0
      (1 : Matrix (Fin d) (Fin d) (ZMod 2)) = 1 := by
  ext i j
  simp only [singleBlockMatrix_apply, Matrix.one_apply, Matrix.zero_apply]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;> by_cases hij : i = j
  · subst hij; simp [hi]
  · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); simp [hi, hj, hij, hne]
  · subst hij; omega
  · simp [hi, hj, hij]
  · subst hij; omega
  · simp [hi, hj, hij]
  · subst hij; simp [hi]
  · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hsub_ne : i.val - 2 ≠ j.val - 2 := by omega
    simp [hi, hj, hij, hsub_ne]

theorem isUnit_singleBlockMatrix {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    {A : Matrix (Fin 2) (Fin 2) (ZMod 2)} (hA : IsUnit A)
    (B : Matrix (Fin 2) (Fin d) (ZMod 2))
    {D : Matrix (Fin d) (Fin d) (ZMod 2)} (hD : IsUnit D) :
    IsUnit (singleBlockMatrix hs hd A B D) := by
  rcases hA with ⟨uA, rfl⟩
  rcases hD with ⟨uD, rfl⟩
  let M := singleBlockMatrix hs hd uA.val B uD.val
  let M' := singleBlockMatrix hs hd (uA⁻¹).val ((uA⁻¹).val * B * (uD⁻¹).val) (uD⁻¹).val
  have h1 : M * M' = 1 := by
    dsimp [M, M']
    rw [singleBlockMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hB : uA.val * ((uA⁻¹).val * B * (uD⁻¹).val) + B * (uD⁻¹).val = 0 := by
      calc uA.val * ((uA⁻¹).val * B * (uD⁻¹).val) + B * (uD⁻¹).val
          = ((uA * uA⁻¹).val * B * (uD⁻¹).val) + B * (uD⁻¹).val := by
              simp [Matrix.mul_assoc]
        _ = B * (uD⁻¹).val + B * (uD⁻¹).val := by simp
        _ = 0 := zmod2_add_self'' _
    rw [hB, singleBlockMatrix_one]
  have h2 : M' * M = 1 := by
    dsimp [M, M']
    rw [singleBlockMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hB : (uA⁻¹).val * B + (uA⁻¹).val * B * (uD⁻¹).val * uD.val = 0 := by
      calc (uA⁻¹).val * B + (uA⁻¹).val * B * (uD⁻¹).val * uD.val
          = (uA⁻¹).val * B + (uA⁻¹).val * B * (uD⁻¹ * uD).val := by
              simp [Matrix.mul_assoc]
        _ = (uA⁻¹).val * B + (uA⁻¹).val * B := by simp
        _ = 0 := zmod2_add_self'' _
    rw [hB, singleBlockMatrix_one]
  exact ⟨⟨M, M', h1, h2⟩, rfl⟩

/-- Under `IsDualTranslationSubgroup hT` and `weakKeySubspace hT = canonicalWeakKeySubspace s d _`
with `d = s - 2` (`s ≥ 3`), the off-diagonal defining vector `Θ_{0, 1}` is nonzero. -/
theorem definingMatrix_01_ne_zero {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)} (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s d (by omega)) :
    definingMatrix hT (by omega : d ≤ s) ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
  have hForm := hasCanonicalBlockForm_of_weakKeySubspace_eq hT (by omega : d ≤ s) hDual hW
  have hfin : Module.finrank (ZMod 2) (weakKeySubspace hT) = d := by
    rw [hW, finrank_canonicalWeakKeySubspace]
  rcases (thm_theta hT (by omega : d ≤ s - 2) hForm).mp ⟨hfin, hDual, hW⟩ with ⟨hDiag, hSym, hInd⟩
  intro hb0
  have hcol0 :
      (fun i : Fin (s - d) ↦ definingMatrix hT (by omega : d ≤ s) i ⟨0, by omega⟩) = 0 := by
    ext i k
    have hi : i.val < 2 := by have := i.isLt; omega
    interval_cases hiv : i.val
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hiv
      rw [hi0, hDiag]; rfl
    · have hi1 : i = ⟨1, by omega⟩ := Fin.ext hiv
      rw [hi1, hSym, hb0]; rfl
  exact hInd.ne_zero ⟨0, by omega⟩ hcol0

/-- Theorem `thm:caratt_ho_semplice` (`sec2_parall.tex` L79–94): for `s ≥ 3`, `d = s - 2`, and an
alternative operation `∘_j` on `Vec s` with `W_{∘_j} = canonicalWeakKeySubspace s d _` and defining
vector `b = Θ_{0, 1}`, a matrix `Λ ∈ (𝔽_2)^{s × s}` lies in `H_{∘_j}` (under `rowLinearEquiv`)
if and only if `Λ = [[A, B], [0_{d,2}, D]]` with `IsUnit A` (`2 × 2`), `IsUnit D` (`d × d`),
`B ∈ (𝔽_2)^{2 × d}`, and `b D = b`. -/
theorem thm_caratt_ho_semplice {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)} (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s d (by omega))
    (b : Vec d) (hb : definingMatrix hT (by omega : d ≤ s) ⟨0, by omega⟩ ⟨1, by omega⟩ = b)
    (Λ : Matrix (Fin s) (Fin s) (ZMod 2)) :
    (∃ u : Matrix.GeneralLinearGroup (Fin s) (ZMod 2),
      u.val = Λ ∧ rowLinearEquiv u ∈ altAutGroup hT) ↔
    ∃ (A : Matrix (Fin 2) (Fin 2) (ZMod 2))
      (B : Matrix (Fin 2) (Fin d) (ZMod 2))
      (D : Matrix (Fin d) (Fin d) (ZMod 2)),
      IsUnit A ∧ IsUnit D ∧ Matrix.vecMul b D = b ∧ Λ = singleBlockMatrix hs hd A B D := by
  have hds : d ≤ s := by omega
  have hForm := hasCanonicalBlockForm_of_weakKeySubspace_eq hT hds hDual hW
  have hb_ne : b ≠ 0 := hb ▸ definingMatrix_01_ne_zero hs hd hT hDual hW
  have htail_formula : ∀ x y : Vec s,
      tailVec hds (altMul hT x y) =
        (x ⟨0, by omega⟩ * y ⟨1, by omega⟩ + x ⟨1, by omega⟩ * y ⟨0, by omega⟩) • b := by
    intro x y; ext k
    rw [altMul_tailVec_sum_eq hT hds hForm hDual]
    have hsum2 : ∀ f : Fin (s - d) → ZMod 2,
        ∑ i : Fin (s - d), f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
      intro f
      let e : Fin 2 ≃ Fin (s - d) := finCongr (by omega : 2 = s - d)
      rw [← Equiv.sum_comp e f, Fin.sum_univ_two]; rfl
    rw [hsum2]; simp_rw [hsum2]
    rw [definingMatrix_diag hT hds ⟨0, by omega⟩, definingMatrix_diag hT hds ⟨1, by omega⟩,
      definingMatrix_symm hT hds ⟨1, by omega⟩ ⟨0, by omega⟩, hb]
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · rintro ⟨u, rfl, hu⟩
    have hC0 : ∀ (M : Matrix.GeneralLinearGroup (Fin s) (ZMod 2)),
        rowLinearEquiv M ∈ altAutGroup hT →
        ∀ (k : Fin d) (c : Fin 2), M.val ⟨2 + k.val, by omega⟩ ⟨c.val, by omega⟩ = 0 := by
      intro M hM k c
      have hk_mem : stdBasis s ⟨2 + k.val, by omega⟩ ∈ weakKeySubspace hT := by
        rw [hW]; exact stdBasis_mem_canonicalWeakKeySubspace hds (by dsimp; omega)
      have hmap_mem : rowLinearEquiv M (stdBasis s ⟨2 + k.val, by omega⟩) ∈ weakKeySubspace hT := by
        rw [← weakKeySubspace_map_eq_of_mem_altAutGroup hT hM]
        exact ⟨stdBasis s ⟨2 + k.val, by omega⟩, hk_mem, rfl⟩
      rw [hW, mem_canonicalWeakKeySubspace_iff, rowLinearEquiv_stdBasis] at hmap_mem
      exact hmap_mem ⟨c.val, by omega⟩ (by dsimp; omega)
    let extractA : Matrix (Fin s) (Fin s) (ZMod 2) → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      fun M ↦ Matrix.of fun i j ↦ M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    let extractB : Matrix (Fin s) (Fin s) (ZMod 2) → Matrix (Fin 2) (Fin d) (ZMod 2) :=
      fun M ↦ Matrix.of fun i k ↦ M ⟨i.val, by omega⟩ ⟨2 + k.val, by omega⟩
    let extractD : Matrix (Fin s) (Fin s) (ZMod 2) → Matrix (Fin d) (Fin d) (ZMod 2) :=
      fun M ↦ Matrix.of fun k l ↦ M ⟨2 + k.val, by omega⟩ ⟨2 + l.val, by omega⟩
    have hdecomp : ∀ (M : Matrix.GeneralLinearGroup (Fin s) (ZMod 2)),
        rowLinearEquiv M ∈ altAutGroup hT →
        M.val = singleBlockMatrix hs hd (extractA M.val) (extractB M.val) (extractD M.val) := by
      intro M hM; ext i j
      simp only [singleBlockMatrix_apply, extractA, extractB, extractD, Matrix.of_apply]
      by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceDIte]
        have hj_eq : (⟨2 + (j.val - 2), by omega⟩ : Fin s) = j := by ext; dsimp; omega
        rw [hj_eq]
      · simp only [hi, hj, ↓reduceDIte]
        have hi_eq : (⟨2 + (i.val - 2), by omega⟩ : Fin s) = i := by ext; dsimp; omega
        rw [← hi_eq]
        exact hC0 M hM ⟨i.val - 2, by omega⟩ ⟨j.val, hj⟩
      · simp only [hi, hj, ↓reduceDIte]
        have hi_eq : (⟨2 + (i.val - 2), by omega⟩ : Fin s) = i := by ext; dsimp; omega
        have hj_eq : (⟨2 + (j.val - 2), by omega⟩ : Fin s) = j := by ext; dsimp; omega
        rw [hi_eq, hj_eq]
    have hmul_id : ∀ (M₁ M₂ : Matrix (Fin s) (Fin s) (ZMod 2)),
        M₁ = singleBlockMatrix hs hd (extractA M₁) (extractB M₁) (extractD M₁) →
        M₂ = singleBlockMatrix hs hd (extractA M₂) (extractB M₂) (extractD M₂) →
        M₁ * M₂ = 1 →
        extractA M₁ * extractA M₂ = 1 ∧ extractD M₁ * extractD M₂ = 1 := by
      intro M₁ M₂ h1 h2 h12
      have hprod : singleBlockMatrix hs hd (extractA M₁ * extractA M₂)
          (extractA M₁ * extractB M₂ + extractB M₁ * extractD M₂)
          (extractD M₁ * extractD M₂) = singleBlockMatrix hs hd 1 0 1 := by
        rw [← singleBlockMatrix_mul, ← h1, ← h2, h12, singleBlockMatrix_one]
      refine ⟨?_, ?_⟩
      · ext i j
        have h := congrFun (congrFun hprod ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
        simpa [singleBlockMatrix_apply, i.isLt, j.isLt] using h
      · ext k l
        have h := congrFun (congrFun hprod ⟨2 + k.val, by omega⟩) ⟨2 + l.val, by omega⟩
        have hk : ¬ (2 + k.val < 2) := by omega
        have hl : ¬ (2 + l.val < 2) := by omega
        have hk_eq : (⟨2 + k.val - 2, by omega⟩ : Fin d) = k := Fin.ext (by dsimp; omega)
        have hl_eq : (⟨2 + l.val - 2, by omega⟩ : Fin d) = l := Fin.ext (by dsimp; omega)
        simp only [singleBlockMatrix_apply, hk, hl, ↓reduceDIte, hk_eq, hl_eq, Matrix.one_apply,
          Fin.ext_iff] at h
        simpa [Matrix.one_apply, Fin.ext_iff] using h
    have hu_inv : rowLinearEquiv u⁻¹ ∈ altAutGroup hT := by
      rw [← rowLinearEquiv_symm]; exact (altAutGroup hT).inv_mem hu
    have hu_eq := hdecomp u hu
    have hu_inv_eq := hdecomp u⁻¹ hu_inv
    obtain ⟨hA_r, hD_r⟩ := hmul_id u.val (u⁻¹).val hu_eq hu_inv_eq
      (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    obtain ⟨hA_l, hD_l⟩ := hmul_id (u⁻¹).val u.val hu_inv_eq hu_eq
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    have hA_unit : IsUnit (extractA u.val) :=
      ⟨⟨extractA u.val, extractA (u⁻¹).val, hA_r, hA_l⟩, rfl⟩
    have hD_unit : IsUnit (extractD u.val) :=
      ⟨⟨extractD u.val, extractD (u⁻¹).val, hD_r, hD_l⟩, rfl⟩
    have hbD : Matrix.vecMul b (extractD u.val) = b := by
      let e₀ := stdBasis s ⟨0, by omega⟩
      let e₁ := stdBasis s ⟨1, by omega⟩
      have hmul_pres := (mem_altAutGroup_iff_altMul hT).mp hu e₀ e₁
      have htail_pres := congrArg (tailVec hds) hmul_pres
      have hleft : tailVec hds (rowLinearEquiv u (altMul hT e₀ e₁)) =
          Matrix.vecMul b (extractD u.val) := by
        rw [rowLinearEquiv_apply, hu_eq]
        ext k
        rw [tailVec_apply]
        have hidx : (⟨s - d + k.val, by omega⟩ : Fin s) = ⟨2 + k.val, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx, vecMul_singleBlockMatrix_tail hs hd]
        have h0 : ∑ a : Fin 2, altMul hT e₀ e₁ ⟨a.val, by omega⟩ * extractB u.val a k = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by
            rw [altMul_apply_lt_of_hasCanonicalBlockForm hT hds hForm e₀ e₁ (by dsimp; omega),
              zero_mul]
        have htail_e01 : tailVec hds (altMul hT e₀ e₁) = b := by
          rw [htail_formula]; simp [e₀, e₁, stdBasis_apply]
        rw [h0, zero_add, htail_e01]
        congr 1
        ext i j; simp only [extractD, singleBlockMatrix_apply, Matrix.of_apply]
        have hi : ¬ (2 + i.val < 2) := by omega
        have hj : ¬ (2 + j.val < 2) := by omega
        simp only [hi, hj, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hright : tailVec hds (altMul hT (rowLinearEquiv u e₀) (rowLinearEquiv u e₁)) = b := by
        rw [htail_formula]
        have hdet : (rowLinearEquiv u e₀ ⟨0, by omega⟩ * rowLinearEquiv u e₁ ⟨1, by omega⟩ +
            rowLinearEquiv u e₀ ⟨1, by omega⟩ * rowLinearEquiv u e₁ ⟨0, by omega⟩) =
            (extractA u.val).det := by
          rw [rowLinearEquiv_stdBasis, rowLinearEquiv_stdBasis]
          simp only [extractA, Matrix.of_apply, Matrix.det_fin_two, sub_eq_add_neg]
          congr 1; exact (CharTwo.neg_eq _).symm
        rw [hdet, det_eq_one_of_isUnit_zmod2 hA_unit, one_smul]
      rw [← hleft, ← hright, htail_pres]
    exact ⟨extractA u.val, extractB u.val, extractD u.val, hA_unit, hD_unit, hbD, hu_eq⟩
  · rintro ⟨A, B, D, hA, hD, hbD, rfl⟩
    obtain ⟨u, hu_val⟩ := isUnit_singleBlockMatrix hs hd hA B hD
    refine ⟨u, hu_val, ?_⟩
    rw [mem_altAutGroup_iff_altMul]
    intro x y; ext r
    rw [rowLinearEquiv_apply, rowLinearEquiv_apply, rowLinearEquiv_apply, hu_val]
    by_cases hr : r.val < 2
    · have hr_eq : (⟨(⟨r.val, hr⟩ : Fin 2).val, by omega⟩ : Fin s) = r := Fin.ext rfl
      rw [← hr_eq, vecMul_singleBlockMatrix_lt hs hd A B D _ ⟨r.val, hr⟩,
        altMul_apply_lt_of_hasCanonicalBlockForm hT hds hForm _ _ (by dsimp; omega)]
      exact Finset.sum_eq_zero fun a _ ↦ by
        rw [altMul_apply_lt_of_hasCanonicalBlockForm hT hds hForm x y (by dsimp; omega), zero_mul]
    · have hr_eq : (⟨2 + (⟨r.val - 2, by omega⟩ : Fin d).val, by omega⟩ : Fin s) = r := by
        ext; dsimp; omega
      rw [← hr_eq]
      have hleft_k :
          Matrix.vecMul (altMul hT x y) (singleBlockMatrix hs hd A B D)
            ⟨2 + (⟨r.val - 2, by omega⟩ : Fin d).val, by omega⟩ =
          (x ⟨0, by omega⟩ * y ⟨1, by omega⟩ + x ⟨1, by omega⟩ * y ⟨0, by omega⟩) *
            b ⟨r.val - 2, by omega⟩ := by
        rw [vecMul_singleBlockMatrix_tail hs hd A B D _ ⟨r.val - 2, by omega⟩]
        have h0 : ∑ a : Fin 2, altMul hT x y ⟨a.val, by omega⟩ * B a ⟨r.val - 2, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by
            rw [altMul_apply_lt_of_hasCanonicalBlockForm hT hds hForm x y (by dsimp; omega),
              zero_mul]
        rw [h0, zero_add, htail_formula, Matrix.smul_vecMul, hbD]; rfl
      have hright_k :
          altMul hT (Matrix.vecMul x (singleBlockMatrix hs hd A B D))
            (Matrix.vecMul y (singleBlockMatrix hs hd A B D))
            ⟨2 + (⟨r.val - 2, by omega⟩ : Fin d).val, by omega⟩ =
          (x ⟨0, by omega⟩ * y ⟨1, by omega⟩ + x ⟨1, by omega⟩ * y ⟨0, by omega⟩) *
            b ⟨r.val - 2, by omega⟩ := by
        have hidx : (⟨2 + (⟨r.val - 2, by omega⟩ : Fin d).val, by omega⟩ : Fin s) =
            ⟨s - d + (⟨r.val - 2, by omega⟩ : Fin d).val, by omega⟩ := by ext; dsimp; omega
        rw [hidx, ← tailVec_apply hds
          (altMul hT (Matrix.vecMul x (singleBlockMatrix hs hd A B D))
            (Matrix.vecMul y (singleBlockMatrix hs hd A B D))) ⟨r.val - 2, by omega⟩,
          htail_formula, Pi.smul_apply, smul_eq_mul]
        congr 1
        let x2 : Vec 2 := fun a ↦ x ⟨a.val, by omega⟩
        let y2 : Vec 2 := fun a ↦ y ⟨a.val, by omega⟩
        have hx : ∀ a : Fin 2, Matrix.vecMul x (singleBlockMatrix hs hd A B D) ⟨a.val, by omega⟩ =
            Matrix.vecMul x2 A a := fun a ↦ vecMul_singleBlockMatrix_lt hs hd A B D x a
        have hy : ∀ a : Fin 2, Matrix.vecMul y (singleBlockMatrix hs hd A B D) ⟨a.val, by omega⟩ =
            Matrix.vecMul y2 A a := fun a ↦ vecMul_singleBlockMatrix_lt hs hd A B D y a
        have hx0 := hx 0; have hx1 := hx 1; have hy0 := hy 0; have hy1 := hy 1
        simp only [Fin.val_zero, Fin.val_one] at hx0 hx1 hy0 hy1
        rw [hx0, hx1, hy0, hy1]
        change det2 (Matrix.vecMul x2 A) (Matrix.vecMul y2 A) = det2 x2 y2
        rw [det2_vecMul, det_eq_one_of_isUnit_zmod2 hA, one_mul]
      rw [hleft_k, hright_k]

/-- Corollary of `thm_caratt_ho_semplice` for elements `u : GL(Fin s, ZMod 2)`. -/
theorem mem_altAutGroup_rowLinearEquiv_iff {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)} (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s d (by omega))
    (b : Vec d) (hb : definingMatrix hT (by omega : d ≤ s) ⟨0, by omega⟩ ⟨1, by omega⟩ = b)
    (u : Matrix.GeneralLinearGroup (Fin s) (ZMod 2)) :
    rowLinearEquiv u ∈ altAutGroup hT ↔
    ∃ (A : Matrix (Fin 2) (Fin 2) (ZMod 2))
      (B : Matrix (Fin 2) (Fin d) (ZMod 2))
      (D : Matrix (Fin d) (Fin d) (ZMod 2)),
      IsUnit A ∧ IsUnit D ∧ Matrix.vecMul b D = b ∧ u.val = singleBlockMatrix hs hd A B D := by
  rw [← thm_caratt_ho_semplice hs hd hT hDual hW b hb u.val]
  exact ⟨fun h ↦ ⟨u, rfl, h⟩, fun ⟨u', hu', h⟩ ↦ by
    have : u' = u := Units.ext hu'
    rwa [← this]⟩

end SingleBlockAut

/-! ### Parallel Alternative Operations (`sec2_parall.tex` L39–67) -/

section ParallelAltOp

/-- Predicate expressing that `hT` acts componentwise on `Fin b → Vec s` via the family of
alternative operations `(Tj, hTj)` (`sec2_parall.tex` Definition L39–56). -/
def IsParallelAltOpWith {b s : ℕ}
    {T : Subgroup ((Fin b → Vec s) ≃ᵃ[ZMod 2] (Fin b → Vec s))}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s))
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)) : Prop :=
  ∀ (x y : Fin b → Vec s) (j : Fin b), altAdd hT x y j = altAdd (hTj j) (x j) (y j)

theorem isParallelAltOpWith_def {b s : ℕ}
    {T : Subgroup ((Fin b → Vec s) ≃ᵃ[ZMod 2] (Fin b → Vec s))}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s))
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)) :
    IsParallelAltOpWith hT Tj hTj =
      (∀ (x y : Fin b → Vec s) (j : Fin b), altAdd hT x y j = altAdd (hTj j) (x j) (y j)) := by
  rw [IsParallelAltOpWith]

/-- An alternative operation on `Fin b → Vec s` is parallel if there exist block operations
`(Tj, hTj)` on `Vec s` realizing `altAdd hT` componentwise. -/
def IsParallelAltOp {b s : ℕ}
    {T : Subgroup ((Fin b → Vec s) ≃ᵃ[ZMod 2] (Fin b → Vec s))}
    (hT : IsRegularElemAbelianTwoSubgroup T) : Prop :=
  ∃ (Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s))
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)),
    IsParallelAltOpWith hT Tj hTj

theorem isParallelAltOp_def {b s : ℕ}
    {T : Subgroup ((Fin b → Vec s) ≃ᵃ[ZMod 2] (Fin b → Vec s))}
    (hT : IsRegularElemAbelianTwoSubgroup T) :
    IsParallelAltOp hT =
      (∃ (Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s))
        (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)),
        IsParallelAltOpWith hT Tj hTj) := by
  rw [IsParallelAltOp]

/-- The componentwise translation `x ↦ (j ↦ altTrans (hTj j) (a j) (x j))` on `Fin b → Vec s`. -/
noncomputable def parallelAltTrans {b s : ℕ}
    {Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j))
    (a : Fin b → Vec s) : (Fin b → Vec s) ≃ᵃ[ZMod 2] (Fin b → Vec s) where
  toFun x j := altTrans (hTj j) (a j) (x j)
  invFun x j := (altTrans (hTj j) (a j)).symm (x j)
  left_inv x := funext fun j ↦ (altTrans (hTj j) (a j)).symm_apply_apply (x j)
  right_inv x := funext fun j ↦ (altTrans (hTj j) (a j)).apply_symm_apply (x j)
  linear :=
    { toFun := fun x j ↦ (altTrans (hTj j) (a j)).linear (x j)
      invFun := fun x j ↦ (altTrans (hTj j) (a j)).linear.symm (x j)
      left_inv := fun x ↦ funext fun j ↦ (altTrans (hTj j) (a j)).linear.symm_apply_apply (x j)
      right_inv := fun x ↦ funext fun j ↦ (altTrans (hTj j) (a j)).linear.apply_symm_apply (x j)
      map_add' := fun x y ↦ funext fun j ↦ (altTrans (hTj j) (a j)).linear.map_add (x j) (y j)
      map_smul' := fun c x ↦ funext fun j ↦ (altTrans (hTj j) (a j)).linear.map_smul c (x j) }
  map_vadd' p v := funext fun j ↦ (altTrans (hTj j) (a j)).map_vadd (p j) (v j)

theorem parallelAltTrans_def {b s : ℕ}
    {Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j))
    (a : Fin b → Vec s) :
    (parallelAltTrans hTj a : (Fin b → Vec s) → (Fin b → Vec s)) =
      fun x j ↦ altTrans (hTj j) (a j) (x j) := by
  rw [parallelAltTrans]; rfl

@[simp]
theorem parallelAltTrans_apply {b s : ℕ}
    {Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j))
    (a x : Fin b → Vec s) (j : Fin b) :
    parallelAltTrans hTj a x j = altTrans (hTj j) (a j) (x j) := by
  rw [parallelAltTrans_def]

@[simp]
theorem parallelAltTrans_zero {b s : ℕ}
    {Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)) :
    parallelAltTrans hTj 0 = 1 := by
  ext x j; simp

theorem parallelAltTrans_mul {b s : ℕ}
    {Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j))
    (a c : Fin b → Vec s) :
    parallelAltTrans hTj a * parallelAltTrans hTj c =
      parallelAltTrans hTj (fun j ↦ altAdd (hTj j) (c j) (a j)) := by
  refine AffineEquiv.ext fun x ↦ funext fun j ↦ ?_
  simp only [AffineEquiv.coe_mul, Function.comp_apply, parallelAltTrans_apply]
  have hm := congrArg (fun τ : Vec s ≃ᵃ[ZMod 2] Vec s ↦ τ (x j))
    (altTrans_mul_altTrans (hTj j) (a j) (c j))
  simpa only [AffineEquiv.coe_mul, Function.comp_apply] using hm

@[simp]
theorem parallelAltTrans_mul_self {b s : ℕ}
    {Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j))
    (a : Fin b → Vec s) :
    parallelAltTrans hTj a * parallelAltTrans hTj a = 1 := by
  rw [parallelAltTrans_mul]
  have h0 : (fun j : Fin b ↦ altAdd (hTj j) (a j) (a j)) = 0 := funext fun j ↦ altAdd_self _ _
  rw [h0, parallelAltTrans_zero]

/-- The parallel regular elementary abelian `2`-subgroup on `Fin b → Vec s` assembled from block
subgroups `Tj j ≤ AGL(Vec s, +)`. -/
noncomputable def parallelAltSubgroup {b s : ℕ}
    (Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s))
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)) :
    Subgroup ((Fin b → Vec s) ≃ᵃ[ZMod 2] (Fin b → Vec s)) where
  carrier := Set.range (parallelAltTrans hTj)
  one_mem' := ⟨0, parallelAltTrans_zero hTj⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨c, rfl⟩
    exact ⟨_, (parallelAltTrans_mul hTj a c).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, mul_eq_one_iff_eq_inv.mp (parallelAltTrans_mul_self hTj a)⟩

theorem parallelAltSubgroup_def {b s : ℕ}
    (Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s))
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)) :
    (parallelAltSubgroup Tj hTj : Set ((Fin b → Vec s) ≃ᵃ[ZMod 2] (Fin b → Vec s))) =
      Set.range (parallelAltTrans hTj) := by
  rw [parallelAltSubgroup]; rfl

@[simp]
theorem mem_parallelAltSubgroup_iff {b s : ℕ}
    (Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s))
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j))
    {τ : (Fin b → Vec s) ≃ᵃ[ZMod 2] (Fin b → Vec s)} :
    τ ∈ parallelAltSubgroup Tj hTj ↔ ∃ a : Fin b → Vec s, parallelAltTrans hTj a = τ := by
  rw [← SetLike.mem_coe, parallelAltSubgroup_def]; rfl

theorem isRegularElemAbelianTwoSubgroup_parallelAltSubgroup {b s : ℕ}
    (Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s))
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)) :
    IsRegularElemAbelianTwoSubgroup (parallelAltSubgroup Tj hTj) := by
  refine ⟨?_, fun a ↦ ⟨parallelAltTrans hTj a, ⟨⟨a, rfl⟩, ?_⟩, ?_⟩⟩
  · rintro _ ⟨a, rfl⟩; exact parallelAltTrans_mul_self hTj a
  · ext j; simp
  · rintro _ ⟨⟨c, rfl⟩, hc0⟩
    refine AffineEquiv.ext fun x ↦ funext fun j ↦ ?_
    have hj := congrFun hc0 j
    simp only [parallelAltTrans_apply, Pi.zero_apply, altTrans_apply_zero] at hj
    simp only [parallelAltTrans_apply, hj]

theorem isParallelAltOpWith_parallelAltSubgroup {b s : ℕ}
    (Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s))
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)) :
    IsParallelAltOpWith (isRegularElemAbelianTwoSubgroup_parallelAltSubgroup Tj hTj) Tj hTj := by
  intro x y j
  rw [altAdd_def, (altTrans_eq_iff (isRegularElemAbelianTwoSubgroup_parallelAltSubgroup Tj hTj)).mpr
    ⟨⟨y, rfl⟩, by ext i; simp⟩, parallelAltTrans_apply, altAdd_def]

theorem isParallelAltOp_parallelAltSubgroup {b s : ℕ}
    (Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s))
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)) :
    IsParallelAltOp (isRegularElemAbelianTwoSubgroup_parallelAltSubgroup Tj hTj) :=
  ⟨Tj, hTj, isParallelAltOpWith_parallelAltSubgroup Tj hTj⟩

theorem altMul_eq_of_isParallelAltOpWith {b s : ℕ}
    {T : Subgroup ((Fin b → Vec s) ≃ᵃ[ZMod 2] (Fin b → Vec s))}
    {hT : IsRegularElemAbelianTwoSubgroup T}
    {Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    {hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)}
    (hPar : IsParallelAltOpWith hT Tj hTj)
    (x y : Fin b → Vec s) (j : Fin b) :
    altMul hT x y j = altMul (hTj j) (x j) (y j) := by
  simp only [altMul_def, Pi.add_apply, hPar x y j]

theorem mem_weakKeySubspace_iff_of_isParallelAltOpWith {b s : ℕ}
    {T : Subgroup ((Fin b → Vec s) ≃ᵃ[ZMod 2] (Fin b → Vec s))}
    {hT : IsRegularElemAbelianTwoSubgroup T}
    {Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    {hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)}
    (hPar : IsParallelAltOpWith hT Tj hTj)
    (k : Fin b → Vec s) :
    k ∈ weakKeySubspace hT ↔ ∀ j : Fin b, k j ∈ weakKeySubspace (hTj j) := by
  simp only [mem_weakKeySubspace_iff]
  constructor
  · intro hk j xj
    have h := congrFun (hk (fun _ ↦ xj)) j
    rw [hPar, Pi.add_apply] at h; exact h
  · intro hk x; exact funext fun j ↦ by rw [hPar, Pi.add_apply]; exact hk j (x j)

theorem eq_parallelAltSubgroup_of_isParallelAltOpWith {b s : ℕ}
    {T : Subgroup ((Fin b → Vec s) ≃ᵃ[ZMod 2] (Fin b → Vec s))}
    {hT : IsRegularElemAbelianTwoSubgroup T}
    {Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    {hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)}
    (hPar : IsParallelAltOpWith hT Tj hTj) :
    T = parallelAltSubgroup Tj hTj := by
  ext τ
  rw [mem_parallelAltSubgroup_iff]
  constructor
  · intro hτ
    refine ⟨τ 0, ?_⟩
    have hτ_eq : altTrans hT (τ 0) = τ := (altTrans_eq_iff hT).mpr ⟨hτ, rfl⟩
    refine AffineEquiv.ext fun x ↦ funext fun j ↦ ?_
    calc parallelAltTrans hTj (τ 0) x j
        = altAdd (hTj j) (x j) (τ 0 j) := by rw [parallelAltTrans_apply, altAdd_def]
      _ = altAdd hT x (τ 0) j := (hPar x (τ 0) j).symm
      _ = τ x j := by rw [altAdd_def, hτ_eq]
  · rintro ⟨a, rfl⟩
    have heq : altTrans hT a = parallelAltTrans hTj a := by
      refine AffineEquiv.ext fun x ↦ funext fun j ↦ ?_
      calc altTrans hT a x j
          = altAdd hT x a j := by rw [altAdd_def]
        _ = altAdd (hTj j) (x j) (a j) := hPar x a j
        _ = parallelAltTrans hTj a x j := by rw [parallelAltTrans_apply, altAdd_def]
    rw [← heq]
    exact altTrans_mem hT a

end ParallelAltOp

/-! ### Conjugation Theorems (`sec2_parall.tex` L97–133) -/

section Conjugation

/-- Conjugating a regular elementary abelian `2`-subgroup `T ≤ AGL(V, +)` by `g ∈ GL(V, +)`
yields a regular elementary abelian `2`-subgroup `T^g`. -/
theorem isRegularElemAbelianTwoSubgroup_map_conj
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) {T : Subgroup (V ≃ᵃ[ZMod 2] V)}
    (hT : IsRegularElemAbelianTwoSubgroup T) :
    IsRegularElemAbelianTwoSubgroup (T.map (MulAut.conj g.toAffineEquiv).toMonoidHom) := by
  have hinv_aff : (g.toAffineEquiv)⁻¹ = g.symm.toAffineEquiv := by ext x; rfl
  refine ⟨?_, fun a ↦ ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    ext x
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hinv_aff, AffineEquiv.coe_mul,
      Function.comp_apply, LinearEquiv.coe_toAffineEquiv, LinearEquiv.symm_apply_apply,
      AffineEquiv.coe_one, id_eq]
    have hτ2 := congrArg (fun σ : V ≃ᵃ[ZMod 2] V ↦ σ (g.symm x)) (hT.1 τ hτ)
    simp only [AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.coe_one, id_eq] at hτ2
    rw [hτ2, g.apply_symm_apply]
  · refine ⟨(MulAut.conj g.toAffineEquiv).toMonoidHom (altTrans hT (g.symm a)),
      ⟨⟨altTrans hT (g.symm a), altTrans_mem hT _, rfl⟩, ?_⟩, ?_⟩
    · simp [MulAut.conj_apply, hinv_aff]
    · rintro _ ⟨⟨τ, hτ, rfl⟩, h0⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hinv_aff, AffineEquiv.coe_mul,
        Function.comp_apply, LinearEquiv.coe_toAffineEquiv, map_zero] at h0
      have hτ_eq : altTrans hT (g.symm a) = τ :=
        (altTrans_eq_iff hT).mpr ⟨hτ, g.injective (by simpa using h0)⟩
      rw [hτ_eq]

theorem altAdd_map_conj
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) {T : Subgroup (V ≃ᵃ[ZMod 2] V)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (a b : V) :
    altAdd (isRegularElemAbelianTwoSubgroup_map_conj g hT) a b =
      g (altAdd hT (g.symm a) (g.symm b)) := by
  have hinv_aff : (g.toAffineEquiv)⁻¹ = g.symm.toAffineEquiv := by ext x; rfl
  have hmem : (MulAut.conj g.toAffineEquiv).toMonoidHom (altTrans hT (g.symm b)) ∈
      T.map (MulAut.conj g.toAffineEquiv).toMonoidHom :=
    ⟨altTrans hT (g.symm b), altTrans_mem hT _, rfl⟩
  have h0 : (MulAut.conj g.toAffineEquiv).toMonoidHom (altTrans hT (g.symm b)) 0 = b := by
    simp [MulAut.conj_apply, hinv_aff]
  have htrans :=
    (altTrans_eq_iff (isRegularElemAbelianTwoSubgroup_map_conj g hT)).mpr ⟨hmem, h0⟩
  have ha := congrArg (fun τ : V ≃ᵃ[ZMod 2] V ↦ τ a) htrans
  simpa [altAdd_def, MulAut.conj_apply, hinv_aff] using ha

theorem isDualTranslationSubgroup_map_conj
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) {T : Subgroup (V ≃ᵃ[ZMod 2] V)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hDual : IsDualTranslationSubgroup hT) :
    IsDualTranslationSubgroup (isRegularElemAbelianTwoSubgroup_map_conj g hT) := by
  rw [isDualTranslationSubgroup_def, Subgroup.map_le_iff_le_comap]; intro τ hτ
  rcases mem_xorTranslationSubgroup_iff.mp hτ with ⟨a, rfl⟩
  rw [Subgroup.mem_comap, altAGLPerm_def, Subgroup.mem_normalizer_iff]
  have hinv_aff : (g.toAffineEquiv)⁻¹ = g.symm.toAffineEquiv := by ext x; rfl
  have hconj_id : ∀ (c : V) (σ : V ≃ᵃ[ZMod 2] V),
      affineToPerm (xorTrans c) *
        affineToPerm ((MulAut.conj g.toAffineEquiv).toMonoidHom σ) *
        (affineToPerm (xorTrans c))⁻¹ =
      affineToPerm g.toAffineEquiv *
        (affineToPerm (xorTrans (g.symm c)) * affineToPerm σ *
          (affineToPerm (xorTrans (g.symm c)))⁻¹) *
        (affineToPerm g.toAffineEquiv)⁻¹ := by
    intro c σ
    simp only [← map_inv, ← map_mul]
    congr 1; ext x
    simp [MulAut.conj_apply, hinv_aff, map_add]
  have hmem_norm : affineToPerm (xorTrans (g.symm a)) ∈
      Subgroup.normalizer (T.map affineToPerm) := by
    rw [← altAGLPerm_def]
    exact hDual (Subgroup.mem_map.mpr
      ⟨xorTrans (g.symm a), xorTrans_mem_xorTranslationSubgroup _, rfl⟩)
  intro π; constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    rw [hconj_id a σ]
    have hnorm := (Subgroup.mem_normalizer_iff.mp hmem_norm (affineToPerm σ)).mp
      (Subgroup.mem_map.mpr ⟨σ, hσ, rfl⟩)
    rcases Subgroup.mem_map.mp hnorm with ⟨σ', hσ', hσ'eq⟩
    rw [← hσ'eq]
    refine Subgroup.mem_map.mpr ⟨(MulAut.conj g.toAffineEquiv).toMonoidHom σ',
      Subgroup.mem_map.mpr ⟨σ', hσ', rfl⟩, ?_⟩
    simp only [← map_inv, ← map_mul]; rfl
  · intro hconj; rcases hconj with ⟨_, ⟨σ, hσ, rfl⟩, hσeq⟩
    have hnorm := (Subgroup.mem_normalizer_iff.mp hmem_norm (affineToPerm σ)).mp
      (Subgroup.mem_map.mpr ⟨σ, hσ, rfl⟩)
    rcases Subgroup.mem_map.mp hnorm with ⟨σ', hσ', hσ'eq⟩
    refine Subgroup.mem_map.mpr ⟨(MulAut.conj g.toAffineEquiv).toMonoidHom σ',
      Subgroup.mem_map.mpr ⟨σ', hσ', rfl⟩, ?_⟩
    have hinv_a : (affineToPerm (xorTrans a))⁻¹ = affineToPerm (xorTrans a) := by
      rw [← map_inv, xorTrans_inv]
    have hπ : π = affineToPerm (xorTrans a) *
        affineToPerm ((MulAut.conj g.toAffineEquiv).toMonoidHom σ) *
        (affineToPerm (xorTrans a))⁻¹ := by
      calc π = (affineToPerm (xorTrans a))⁻¹ *
              (affineToPerm (xorTrans a) * π * (affineToPerm (xorTrans a))⁻¹) *
              affineToPerm (xorTrans a) := by group
        _ = affineToPerm (xorTrans a) *
              affineToPerm ((MulAut.conj g.toAffineEquiv).toMonoidHom σ) *
              (affineToPerm (xorTrans a))⁻¹ := by rw [← hσeq, hinv_a]
    rw [hπ, hconj_id a σ, ← hσ'eq]
    simp only [← map_inv, ← map_mul]; rfl

theorem weakKeySubspace_map_conj
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) {T : Subgroup (V ≃ᵃ[ZMod 2] V)}
    (hT : IsRegularElemAbelianTwoSubgroup T) :
    weakKeySubspace (isRegularElemAbelianTwoSubgroup_map_conj g hT) =
      Submodule.map g.toLinearMap (weakKeySubspace hT) := by
  ext w
  simp only [mem_weakKeySubspace_iff, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · intro hw
    refine ⟨g.symm w, fun u ↦ ?_, g.apply_symm_apply w⟩
    have h := hw (g u)
    rw [altAdd_map_conj g hT, g.symm_apply_apply] at h
    apply g.injective
    rw [h, map_add, g.apply_symm_apply]
  · rintro ⟨v, hv, rfl⟩ x
    rw [altAdd_map_conj g hT, g.symm_apply_apply, hv, map_add, g.apply_symm_apply]

private lemma subgroup_map_conj_trans
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g₁ g₂ : V ≃ₗ[ZMod 2] V) (T : Subgroup (V ≃ᵃ[ZMod 2] V)) :
    (T.map (MulAut.conj g₁.toAffineEquiv).toMonoidHom).map
        (MulAut.conj g₂.toAffineEquiv).toMonoidHom =
      T.map (MulAut.conj (g₁.trans g₂).toAffineEquiv).toMonoidHom := by
  ext τ; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ, hσ, AffineEquiv.ext fun x ↦ rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨(MulAut.conj g₁.toAffineEquiv).toMonoidHom σ, ⟨σ, hσ, rfl⟩,
      AffineEquiv.ext fun x ↦ rfl⟩

private lemma subgroup_map_conj_symm_iff
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) (T₁ T₂ : Subgroup (V ≃ᵃ[ZMod 2] V)) :
    T₂ = T₁.map (MulAut.conj g.toAffineEquiv).toMonoidHom ↔
      T₁ = T₂.map (MulAut.conj g.symm.toAffineEquiv).toMonoidHom := by
  have hid : ∀ S : Subgroup (V ≃ᵃ[ZMod 2] V),
      S.map (MulAut.conj (LinearEquiv.refl (ZMod 2) V).toAffineEquiv).toMonoidHom = S := by
    intro S; ext τ; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨?_, fun h ↦ ⟨τ, h, AffineEquiv.ext fun x ↦ rfl⟩⟩
    rintro ⟨σ, hσ, rfl⟩; convert hσ; ext x; rfl
  constructor
  · rintro rfl
    rw [subgroup_map_conj_trans]
    have hrefl : g.trans g.symm = LinearEquiv.refl (ZMod 2) V := LinearEquiv.self_trans_symm g
    rw [hrefl, hid]
  · rintro rfl
    rw [subgroup_map_conj_trans]
    have hrefl : g.symm.trans g = LinearEquiv.refl (ZMod 2) V := LinearEquiv.symm_trans_self g
    rw [hrefl, hid]

private lemma exists_linearEquiv_send_nonzero_to_stdBasis0 {d : ℕ} (hd : 1 ≤ d)
    {b : Vec d} (hb : b ≠ 0) :
    ∃ L : Vec d ≃ₗ[ZMod 2] Vec d, L b = stdBasis d ⟨0, hd⟩ := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin d, b k₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hb (funext h0)
  have hk₀_one : b k₀ = 1 := by
    rcases zmod2_cases' (b k₀) with h | h
    · exact absurd h hk₀
    · exact h
  let i₀ : Fin d := ⟨0, hd⟩
  let sw : Equiv.Perm (Fin d) := Equiv.swap i₀ k₀
  let L₁ : Vec d ≃ₗ[ZMod 2] Vec d :=
    { toFun := fun v k ↦ v (sw.symm k), invFun := fun v k ↦ v (sw k),
      left_inv := fun v ↦ funext fun k ↦ by simp,
      right_inv := fun v ↦ funext fun k ↦ by simp,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let b' : Vec d := L₁ b
  have hb'0 : b' i₀ = 1 := by change b (sw.symm i₀) = 1; simp [sw, hk₀_one]
  let f₂ : Vec d →ₗ[ZMod 2] Vec d :=
    { toFun := fun v k ↦ if k = i₀ then v i₀ else v k + b' k * v i₀
      map_add' := fun u v ↦ by ext k; dsimp; split_ifs <;> simp [mul_add]; ring
      map_smul' := fun c v ↦ by ext k; dsimp; split_ifs <;> simp [mul_add]; ring }
  let L₂ : Vec d ≃ₗ[ZMod 2] Vec d := LinearEquiv.ofInvolutive f₂ fun v ↦ by
    ext k; dsimp [f₂]; split_ifs with hk
    · rw [hk]
    · rw [add_assoc, zmod2_add_self'', add_zero]
  refine ⟨L₁.trans L₂, funext fun k ↦ ?_⟩
  change f₂ b' k = stdBasis d i₀ k
  dsimp [f₂]; rw [stdBasis_apply]
  split_ifs with hk
  · exact hb'0
  · rw [hb'0, mul_one]; exact zmod2_add_self'' _

private def refDefiningMatrixN2 {s d : ℕ} (hd1 : 1 ≤ d) :
    Matrix (Fin (s - d)) (Fin (s - d)) (Vec d) :=
  Matrix.of fun i j ↦ if i = j then 0 else stdBasis d ⟨0, hd1⟩

private lemma refDefiningMatrixN2_diag {s d : ℕ} (hd1 : 1 ≤ d) (i : Fin (s - d)) :
    refDefiningMatrixN2 (s := s) hd1 i i = 0 := by simp [refDefiningMatrixN2]

private lemma refDefiningMatrixN2_symm {s d : ℕ} (hd1 : 1 ≤ d) (i j : Fin (s - d)) :
    refDefiningMatrixN2 (s := s) hd1 i j = refDefiningMatrixN2 (s := s) hd1 j i := by
  simp only [refDefiningMatrixN2, Matrix.of_apply]; split_ifs with h1 h2 h3 <;> simp_all [eq_comm]

private lemma refDefiningMatrixN2_indep {s d : ℕ} (hd : d = s - 2) (hd1 : 1 ≤ d) :
    LinearIndependent (ZMod 2) (fun j i ↦ refDefiningMatrixN2 (s := s) hd1 i j) := by
  rw [Fintype.linearIndependent_iff]; intro a ha j
  have hsum2 : ∀ f : Fin (s - d) → ZMod 2,
      ∑ r : Fin (s - d), f r = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
    intro f
    let e : Fin 2 ≃ Fin (s - d) := finCongr (by omega : 2 = s - d)
    rw [← Equiv.sum_comp e f, Fin.sum_univ_two]; rfl
  rcases (by have := j.isLt; omega : j.val = 0 ∨ j.val = 1) with hj0 | hj1
  · have hrow := congrFun (congrFun ha ⟨1, by omega⟩) ⟨0, hd1⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
    rw [hsum2] at hrow
    simp only [refDefiningMatrixN2, Matrix.of_apply, Fin.ext_iff, one_ne_zero,
      ↓reduceIte, stdBasis_apply, Pi.zero_apply, add_zero, mul_one, mul_zero] at hrow
    have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj_eq]; exact hrow
  · have hrow := congrFun (congrFun ha ⟨0, by omega⟩) ⟨0, hd1⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
    rw [hsum2] at hrow
    simp only [refDefiningMatrixN2, Matrix.of_apply, Fin.ext_iff, zero_ne_one,
      ↓reduceIte, stdBasis_apply, Pi.zero_apply, zero_add, mul_one, mul_zero] at hrow
    have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
    rw [hj_eq]; exact hrow

private lemma altLinearPart_eq_blockOfDefiningMatrix {s d : ℕ} (hd : d ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hForm : HasCanonicalBlockForm hT hd)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s d hd)
    (a : Vec s) :
    altLinearPart hT a =
      rowLinearEquiv (canonicalBlockGL hd (blockOfDefiningMatrix (definingMatrix hT hd) a)) := by
  have hbasis : ∀ r : Fin s, altLinearPart hT (stdBasis s r) =
      rowLinearEquiv (canonicalBlockGL hd
        (blockOfDefiningMatrix (definingMatrix hT hd) (stdBasis s r))) := by
    intro r
    by_cases hr : r.val < s - d
    · let ir : Fin (s - d) := ⟨r.val, hr⟩
      have hr_eq : (⟨ir.val, by omega⟩ : Fin s) = r := Fin.ext rfl
      rw [← hr_eq]
      rcases (hasCanonicalBlockForm_def hT hd).mp hForm (stdBasis s ⟨ir.val, by omega⟩) with
        ⟨Ea, hEa⟩
      have hEa_eq : Ea = blockOfDefiningMatrix (definingMatrix hT hd)
          (stdBasis s ⟨ir.val, by omega⟩) := by
        ext j m
        have hcol := congrFun (congrArg (fun f : Vec s ≃ₗ[ZMod 2] Vec s ↦
          f (stdBasis s ⟨j.val, by omega⟩)) hEa) ⟨(s - d) + m.val, by omega⟩
        rw [rowLinearEquiv_stdBasis, canonicalBlockGL_val, canonicalBlockMatrix_apply] at hcol
        have hj : (⟨j.val, by omega⟩ : Fin s).val < s - d := j.isLt
        have hm : ¬ (⟨(s - d) + m.val, by omega⟩ : Fin s).val < s - d := by dsimp; omega
        have hsub : (⟨(s - d) + m.val, by omega⟩ : Fin s).val - (s - d) = m.val := by dsimp; omega
        simp only [hj, hm, ↓reduceDIte, hsub] at hcol
        rw [blockOfDefiningMatrix_stdBasis_lt hd, Matrix.of_apply, definingMatrix_apply, hcol]
      rwa [← hEa_eq]
    · have hr_mem : stdBasis s r ∈ weakKeySubspace hT := by
        rw [hW]; exact stdBasis_mem_canonicalWeakKeySubspace hd (by omega)
      have hblk0 : blockOfDefiningMatrix (definingMatrix hT hd) (stdBasis s r) = 0 := by
        ext j m; simp only [blockOfDefiningMatrix_apply, stdBasis_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun i _ ↦ by
          have hne : (⟨i.val, by omega⟩ : Fin s) ≠ r := fun h ↦ hr (h ▸ i.isLt)
          simp [hne]
      rw [(mem_weakKeySubspace_iff_altLinearPart_eq_one hT).mp hr_mem, hblk0,
        canonicalBlockGL_zero, rowLinearEquiv_one]
  rw [vec_eq_sum_stdBasis a]; classical
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simp [altLinearPart_zero, blockOfDefiningMatrix_zero]
  | @insert r S hr ih =>
    rw [Finset.sum_insert hr, altLinearPart_add hT hDual, ih, blockOfDefiningMatrix_add,
      add_comm (blockOfDefiningMatrix _ (a r • stdBasis s r)),
      ← canonicalBlockGL_mul, rowLinearEquiv_mul]
    congr 1
    rcases zmod2_cases' (a r) with h0 | h1
    · simp [h0, altLinearPart_zero, blockOfDefiningMatrix_zero]
    · rw [h1, one_smul]; exact hbasis r

private lemma conj_to_refSubgroupN2 {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2) (hd1 : 1 ≤ d)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hdim : Module.finrank (ZMod 2) (weakKeySubspace hT) = d) :
    ∃ g : Vec s ≃ₗ[ZMod 2] Vec s,
      subgroupOfDefiningMatrix (by omega : d ≤ s)
        (refDefiningMatrixN2_diag (s := s) hd1) (refDefiningMatrixN2_symm (s := s) hd1)
        (refDefiningMatrixN2_indep hd hd1) =
        T.map (MulAut.conj g.toAffineEquiv).toMonoidHom := by
  have hds : d ≤ s := by omega
  let W := weakKeySubspace hT
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  have hfin_sum := Submodule.finrank_add_eq_of_isCompl hWU
  rw [Module.finrank_pi, Fintype.card_fin] at hfin_sum
  have hdimU : Module.finrank (ZMod 2) U = 2 := by dsimp [W] at hfin_sum hdim; omega
  let bW : Module.Basis (Fin d) (ZMod 2) W := Module.finBasisOfFinrankEq (ZMod 2) W hdim
  let bU : Module.Basis (Fin 2) (ZMod 2) U := Module.finBasisOfFinrankEq (ZMod 2) U hdimU
  let eWU : (↥W × ↥U) ≃ₗ[ZMod 2] Vec s := W.prodEquivOfIsCompl U hWU
  let splitVec : (Vec d × Vec 2) ≃ₗ[ZMod 2] Vec s :=
    { toFun := fun p r ↦ if hr : r.val < 2 then p.2 ⟨r.val, hr⟩ else p.1 ⟨r.val - 2, by omega⟩
      invFun := fun v ↦ (fun k ↦ v ⟨2 + k.val, by omega⟩, fun a ↦ v ⟨a.val, by omega⟩)
      left_inv := fun ⟨w, u⟩ ↦ Prod.ext
        (funext fun k ↦ by
          dsimp; have hk : ¬ (2 + k.val < 2) := by omega
          simp only [hk, ↓reduceDIte]; exact congrArg w (Fin.ext (by dsimp; omega)))
        (funext fun a ↦ by dsimp; simp only [a.isLt, ↓reduceDIte])
      right_inv := fun v ↦ funext fun r ↦ by
        dsimp; split_ifs with hr
        · rfl
        · exact congrArg v (Fin.ext (by dsimp; omega))
      map_add' := fun p q ↦ funext fun r ↦ by dsimp; split_ifs <;> rfl
      map_smul' := fun c p ↦ funext fun r ↦ by dsimp; split_ifs <;> rfl }
  let g₁ : Vec s ≃ₗ[ZMod 2] Vec s :=
    eWU.symm.trans
      (((bW.repr.trans (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin d))).prodCongr
        (bU.repr.trans (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin 2)))).trans splitVec)
  have hg₁_W : Submodule.map g₁.toLinearMap W = canonicalWeakKeySubspace s d hds := by
    ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_canonicalWeakKeySubspace_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩ r hr
      have hw_eq : eWU.symm w = (⟨w, hw⟩, (0 : ↥U)) :=
        eWU.symm_apply_eq.mpr (by change w = w + 0; exact (add_zero w).symm)
      dsimp [g₁, splitVec]; rw [hw_eq]; simp [show r.val < 2 by omega]
    · intro hv
      let y : Fin d →₀ ZMod 2 :=
        (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin d)).symm
          (fun k ↦ v ⟨2 + k.val, by omega⟩)
      refine ⟨(bW.repr.symm y).1, (bW.repr.symm y).2, funext fun r ↦ ?_⟩
      have hw_eq : eWU.symm ((bW.repr.symm y).1) = (bW.repr.symm y, (0 : ↥U)) :=
        eWU.symm_apply_eq.mpr (by
          change ((bW.repr.symm y).1 : Vec s) = (bW.repr.symm y).1 + 0; exact (add_zero _).symm)
      dsimp [g₁, splitVec]; rw [hw_eq]
      simp only [map_zero, LinearEquiv.apply_symm_apply, Pi.zero_apply]
      by_cases hr : r.val < 2
      · simp [hr, hv r (by omega)]
      · simp only [hr, ↓reduceDIte]
        exact congrArg v (Fin.ext (by dsimp; omega))
  let T₁ : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s) := T.map (MulAut.conj g₁.toAffineEquiv).toMonoidHom
  have hT₁ := isRegularElemAbelianTwoSubgroup_map_conj g₁ hT
  have hDual₁ := isDualTranslationSubgroup_map_conj g₁ hT hDual
  have hW₁ : weakKeySubspace hT₁ = canonicalWeakKeySubspace s d hds := by
    rw [weakKeySubspace_map_conj g₁ hT, hg₁_W]
  let b₁ : Vec d := definingMatrix hT₁ hds ⟨0, by omega⟩ ⟨1, by omega⟩
  have hb₁_ne : b₁ ≠ 0 := definingMatrix_01_ne_zero hs hd hT₁ hDual₁ hW₁
  obtain ⟨L, hLb₁⟩ := exists_linearEquiv_send_nonzero_to_stdBasis0 hd1 hb₁_ne
  have htail_g₂ : ∀ (f : Vec d ≃ₗ[ZMod 2] Vec d) (v : Vec s),
      tailVec hds (fun q : Fin s ↦
        if hq : q.val < 2 then v q else f (tailVec hds v) ⟨q.val - 2, by omega⟩) =
        f (tailVec hds v) := fun f v ↦ funext fun k ↦ by
    rw [tailVec_apply]; have hk : ¬ (s - d + k.val < 2) := by omega
    simp only [hk, ↓reduceDIte]
    exact congrArg (f (tailVec hds v)) (Fin.ext (by dsimp; omega))
  let g₂ : Vec s ≃ₗ[ZMod 2] Vec s :=
    { toFun := fun v r ↦ if hr : r.val < 2 then v r else L (tailVec hds v) ⟨r.val - 2, by omega⟩
      invFun := fun v r ↦
        if hr : r.val < 2 then v r else L.symm (tailVec hds v) ⟨r.val - 2, by omega⟩
      left_inv := fun v ↦ funext fun r ↦ by
        dsimp; by_cases hr : r.val < 2
        · simp [hr]
        · simp only [hr, ↓reduceDIte, htail_g₂ L v, LinearEquiv.symm_apply_apply]
          rw [tailVec_apply]; exact congrArg v (Fin.ext (by dsimp; omega))
      right_inv := fun v ↦ funext fun r ↦ by
        dsimp; by_cases hr : r.val < 2
        · simp [hr]
        · simp only [hr, ↓reduceDIte, htail_g₂ L.symm v, LinearEquiv.apply_symm_apply]
          rw [tailVec_apply]; exact congrArg v (Fin.ext (by dsimp; omega))
      map_add' := fun u v ↦ funext fun r ↦ by dsimp; split_ifs <;> simp [map_add]
      map_smul' := fun c v ↦ funext fun r ↦ by dsimp; split_ifs <;> simp [map_smul] }
  let T₂ : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s) := T₁.map (MulAut.conj g₂.toAffineEquiv).toMonoidHom
  have hT₂ := isRegularElemAbelianTwoSubgroup_map_conj g₂ hT₁
  have hDual₂ := isDualTranslationSubgroup_map_conj g₂ hT₁ hDual₁
  have hW₂ : weakKeySubspace hT₂ = canonicalWeakKeySubspace s d hds := by
    rw [weakKeySubspace_map_conj g₂ hT₁, hW₁]
    ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_canonicalWeakKeySubspace_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩ r hr; dsimp [g₂]; simp [show r.val < 2 by omega, hw r hr]
    · intro hv; refine ⟨g₂.symm v, fun r hr ↦ ?_, g₂.apply_symm_apply v⟩
      dsimp [g₂]; simp [show r.val < 2 by omega, hv r hr]
  have hForm₂ := hasCanonicalBlockForm_of_weakKeySubspace_eq hT₂ hds hDual₂ hW₂
  have hΘ₂ : definingMatrix hT₂ hds = refDefiningMatrixN2 (s := s) hd1 := by
    ext i j k
    have h01 : definingMatrix hT₂ hds ⟨0, by omega⟩ ⟨1, by omega⟩ k =
        stdBasis d ⟨0, hd1⟩ k := by
      have htail_b₁ : tailVec hds (altMul hT₁ (stdBasis s ⟨1, by omega⟩)
          (stdBasis s ⟨0, by omega⟩)) = b₁ := funext fun m ↦ by
        rw [tailVec_apply]
        exact (definingMatrix_eq_altMul_tail hT₁ hds ⟨0, by omega⟩ ⟨1, by omega⟩ m).symm
      have hsym_ea : ∀ a : Fin 2,
          g₂.symm (stdBasis s ⟨a.val, by omega⟩) = stdBasis s ⟨a.val, by omega⟩ := fun a ↦
        funext fun r ↦ by
          dsimp [g₂]; by_cases hr : r.val < 2
          · simp [hr]
          · have ht0 : tailVec hds (stdBasis s ⟨a.val, by omega⟩) = 0 := funext fun m ↦ by
              rw [tailVec_apply, stdBasis_apply]
              simp [show (⟨s - d + m.val, by omega⟩ : Fin s) ≠ ⟨a.val, by omega⟩ from fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; have := a.isLt; omega]
            simp only [hr, ↓reduceDIte, ht0, map_zero, Pi.zero_apply, stdBasis_apply]
            split_ifs with heq
            · have := congrArg Fin.val heq; dsimp at this; have := a.isLt; omega
            · rfl
      have hsym_e0 : g₂.symm (stdBasis s ⟨0, by omega⟩) = stdBasis s ⟨0, by omega⟩ := by
        have h := hsym_ea 0; simp only [Fin.val_zero] at h; exact h
      have hsym_e1 : g₂.symm (stdBasis s ⟨1, by omega⟩) = stdBasis s ⟨1, by omega⟩ := by
        have h := hsym_ea 1; simp only [Fin.val_one] at h; exact h
      have hmul_conj : altMul hT₂ (stdBasis s ⟨1, by omega⟩) (stdBasis s ⟨0, by omega⟩) =
          g₂ (altMul hT₁ (stdBasis s ⟨1, by omega⟩) (stdBasis s ⟨0, by omega⟩)) := by
        rw [altMul_def, altAdd_map_conj g₂ hT₁, hsym_e1, hsym_e0]
        have hlin_sum : g₂ (stdBasis s ⟨1, by omega⟩ + stdBasis s ⟨0, by omega⟩) =
            stdBasis s ⟨1, by omega⟩ + stdBasis s ⟨0, by omega⟩ := by
          rw [map_add]
          congr 1
          · conv_lhs => rw [← hsym_e1]; exact g₂.apply_symm_apply _
          · conv_lhs => rw [← hsym_e0]; exact g₂.apply_symm_apply _
        rw [← hlin_sum, ← map_add, ← altMul_def]
      rw [definingMatrix_eq_altMul_tail, hmul_conj]
      have hsub_eq : (⟨s - d + k.val, by omega⟩ : Fin s) = ⟨2 + k.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hsub_eq]; dsimp [g₂]
      have hk_not : ¬ (2 + k.val < 2) := by omega
      simp only [hk_not, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact (congrFun (congrArg L htail_b₁) k).trans (congrFun hLb₁ k)
    rcases (by have := i.isLt; omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1 <;>
      rcases (by have := j.isLt; omega : j.val = 0 ∨ j.val = 1) with hj0 | hj1
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0; have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hi_eq, hj_eq, definingMatrix_diag hT₂ hds ⟨0, by omega⟩]; simp [refDefiningMatrixN2]
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0; have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [hi_eq, hj_eq]
      simp only [refDefiningMatrixN2, Matrix.of_apply, Fin.ext_iff, zero_ne_one, ↓reduceIte]
      exact h01
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1; have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hi_eq, hj_eq]
      simp only [refDefiningMatrixN2, Matrix.of_apply, Fin.ext_iff, one_ne_zero, ↓reduceIte]
      rw [definingMatrix_symm]; exact h01
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1; have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [hi_eq, hj_eq, definingMatrix_diag hT₂ hds ⟨1, by omega⟩]; simp [refDefiningMatrixN2]
  have htrans_eq : ∀ a : Vec s, altTrans hT₂ a =
      affineOfDefiningMatrix hds (refDefiningMatrixN2 (s := s) hd1) a := fun a ↦ by
    ext x
    rw [← altAdd_def, altAdd_eq_linearPart_add,
      altLinearPart_eq_blockOfDefiningMatrix hds hT₂ hDual₂ hForm₂ hW₂ a, hΘ₂,
      affineOfDefiningMatrix_apply, rowLinearEquiv_apply, canonicalBlockGL_val]
  have hT₂_eq_T₀ : subgroupOfDefiningMatrix hds
      (refDefiningMatrixN2_diag (s := s) hd1) (refDefiningMatrixN2_symm (s := s) hd1)
      (refDefiningMatrixN2_indep hd hd1) = T₂ := by
    ext τ; constructor
    · intro hτ
      rcases (mem_subgroupOfDefiningMatrix_iff hds _ _ _).mp hτ with ⟨a, rfl⟩
      rw [← htrans_eq]; exact altTrans_mem hT₂ a
    · intro hτ
      rw [← (altTrans_eq_iff hT₂).mpr ⟨hτ, rfl⟩, mem_subgroupOfDefiningMatrix_iff]
      exact ⟨τ 0, (htrans_eq (τ 0)).symm⟩
  refine ⟨g₁.trans g₂, ?_⟩
  rw [hT₂_eq_T₀, ← subgroup_map_conj_trans]

/-- Theorem `thm:coniugio_n2` (`sec2_parall.tex` L97–100): any two regular elementary abelian
`2`-subgroups `T, T' ≤ AGL(V, +)` on `V = 𝔽_2^s` with `T_+ < AGL(V, ∘), AGL(V, ◇)` and
`dim(W_∘) = dim(W_◇) = s - 2` are conjugate by an element `g ∈ GL(V, +)`. -/
theorem thm_coniugio_n2 {s : ℕ}
    {T T' : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hT' : IsRegularElemAbelianTwoSubgroup T')
    (hDual : IsDualTranslationSubgroup hT)
    (hDual' : IsDualTranslationSubgroup hT')
    (hdim : Module.finrank (ZMod 2) (weakKeySubspace hT) = s - 2)
    (hdim' : Module.finrank (ZMod 2) (weakKeySubspace hT') = s - 2) :
    ∃ g : Vec s ≃ₗ[ZMod 2] Vec s, T' = T.map (MulAut.conj g.toAffineEquiv).toMonoidHom := by
  by_cases hs : 3 ≤ s
  · obtain ⟨g, hg⟩ := conj_to_refSubgroupN2 hs rfl (by omega : 1 ≤ s - 2) hT hDual hdim
    obtain ⟨g', hg'⟩ := conj_to_refSubgroupN2 hs rfl (by omega : 1 ≤ s - 2) hT' hDual' hdim'
    refine ⟨g.trans g'.symm, ?_⟩
    calc T' = (subgroupOfDefiningMatrix (by omega : s - 2 ≤ s)
              (refDefiningMatrixN2_diag (s := s) (by omega : 1 ≤ s - 2))
              (refDefiningMatrixN2_symm (s := s) (by omega : 1 ≤ s - 2))
              (refDefiningMatrixN2_indep rfl (by omega : 1 ≤ s - 2))).map
              (MulAut.conj g'.symm.toAffineEquiv).toMonoidHom :=
          (subgroup_map_conj_symm_iff g' T' _).mp hg'
      _ = (T.map (MulAut.conj g.toAffineEquiv).toMonoidHom).map
            (MulAut.conj g'.symm.toAffineEquiv).toMonoidHom := by rw [hg]
      _ = T.map (MulAut.conj (g.trans g'.symm).toAffineEquiv).toMonoidHom :=
          subgroup_map_conj_trans g g'.symm T
  · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
    · refine ⟨LinearEquiv.refl (ZMod 2) (Vec 0), ?_⟩
      ext τ; have h1 : τ = 1 := AffineEquiv.ext fun x ↦ Subsingleton.elim _ _; subst h1
      refine ⟨fun _ ↦ ⟨1, T.one_mem, AffineEquiv.ext fun x ↦ rfl⟩, fun _ ↦ T'.one_mem⟩
    · refine ⟨LinearEquiv.refl (ZMod 2) (Vec 1), ?_⟩
      have h_aff1 : ∀ σ : Vec 1 ≃ᵃ[ZMod 2] Vec 1, σ = xorTrans (σ 0) := by
        intro σ
        have hlin : σ.linear 1 = 1 := funext fun i ↦ by
          fin_cases i; dsimp only
          rcases zmod2_cases' (σ.linear 1 0) with h0 | h1
          · exfalso; have h10 : σ.linear 1 = 0 := funext fun j ↦ by fin_cases j; exact h0
            exact one_ne_zero (congrFun (σ.linear.injective (h10.trans (map_zero σ.linear).symm)) 0)
          · exact h1
        refine AffineEquiv.ext fun x ↦ ?_
        have hx : x = x 0 • (1 : Vec 1) := funext fun i ↦ by fin_cases i; simp
        have hxv : σ x = σ.linear x +ᵥ σ 0 := by
          simpa using σ.map_vadd (0 : Vec 1) x
        rw [hxv, hx, map_smul, hlin, ← hx]; simp
      have h_eq_xor : ∀ (S : Subgroup (Vec 1 ≃ᵃ[ZMod 2] Vec 1)),
          IsRegularElemAbelianTwoSubgroup S → S = xorTranslationSubgroup (Vec 1) := by
        intro S hS; ext σ; rw [mem_xorTranslationSubgroup_iff]
        refine ⟨fun hσ ↦ ⟨σ 0, (h_aff1 σ).symm⟩, ?_⟩
        rintro ⟨a, rfl⟩
        obtain ⟨σ, ⟨hσ, hσ0⟩, _⟩ := hS.2 a
        have heq := h_aff1 σ; rw [hσ0] at heq; rwa [← heq]
      rw [h_eq_xor T hT, h_eq_xor T' hT']
      ext τ; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      refine ⟨fun h ↦ ⟨τ, h, AffineEquiv.ext fun x ↦ rfl⟩, ?_⟩
      rintro ⟨σ, hσ, rfl⟩; convert hσ; ext x; rfl
    · exfalso
      have hlb := two_sub_mod_le_finrank_weakKeySubspace hT
        (by rw [Module.finrank_pi, Fintype.card_fin]) hDual
      rw [Module.finrank_pi, Fintype.card_fin, hdim] at hlb
      omega

/-- Theorem `thm:coniugio_parallelo` (`sec2_parall.tex` L102–121): any two parallel operations
`∘ = (∘_1, ..., ∘_b)` and `◇ = (◇_1, ..., ◇_b)` on `Fin b → Vec s` with
`dim(W_{∘_j}) = dim(W_{◇_j}) = s - 2` are conjugate by a block-diagonal `g ∈ GL(V, +)`. -/
theorem thm_coniugio_parallelo {b s : ℕ}
    (Tj Tj' : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s))
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j))
    (hTj' : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj' j))
    (hDual : ∀ j : Fin b, IsDualTranslationSubgroup (hTj j))
    (hDual' : ∀ j : Fin b, IsDualTranslationSubgroup (hTj' j))
    (hdim : ∀ j : Fin b, Module.finrank (ZMod 2) (weakKeySubspace (hTj j)) = s - 2)
    (hdim' : ∀ j : Fin b, Module.finrank (ZMod 2) (weakKeySubspace (hTj' j)) = s - 2) :
    ∃ g : (Fin b → Vec s) ≃ₗ[ZMod 2] (Fin b → Vec s),
      parallelAltSubgroup Tj' hTj' =
        (parallelAltSubgroup Tj hTj).map (MulAut.conj g.toAffineEquiv).toMonoidHom := by
  choose gj hgj using fun j : Fin b ↦
    thm_coniugio_n2 (hTj j) (hTj' j) (hDual j) (hDual' j) (hdim j) (hdim' j)
  let g : (Fin b → Vec s) ≃ₗ[ZMod 2] (Fin b → Vec s) := LinearEquiv.piCongrRight gj
  have hinv_aff : (g.toAffineEquiv)⁻¹ = g.symm.toAffineEquiv := by ext x; rfl
  have hinv_aff_j : ∀ j : Fin b, ((gj j).toAffineEquiv)⁻¹ = (gj j).symm.toAffineEquiv := by
    intro j; ext x; rfl
  have hconj_j : ∀ (j : Fin b) (v : Vec s),
      (MulAut.conj (gj j).toAffineEquiv).toMonoidHom (altTrans (hTj j) v) =
        altTrans (hTj' j) (gj j v) := by
    intro j v
    refine ((altTrans_eq_iff (hTj' j)).mpr ⟨?_, by simp [MulAut.conj_apply, hinv_aff_j]⟩).symm
    rw [hgj j]; exact ⟨altTrans (hTj j) v, altTrans_mem (hTj j) v, rfl⟩
  refine ⟨g, ?_⟩
  ext τ
  rw [mem_parallelAltSubgroup_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨parallelAltTrans hTj (g.symm a), ⟨g.symm a, rfl⟩,
      AffineEquiv.ext fun x ↦ funext fun j ↦ ?_⟩
    have hx_j := congrArg (fun φ : Vec s ≃ᵃ[ZMod 2] Vec s ↦ φ (x j)) (hconj_j j ((gj j).symm (a j)))
    rw [LinearEquiv.apply_symm_apply] at hx_j
    simpa [MulAut.conj_apply, hinv_aff, hinv_aff_j, g] using hx_j
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨g a, AffineEquiv.ext fun x ↦ funext fun j ↦ ?_⟩
    have hx_j := congrArg (fun φ : Vec s ≃ᵃ[ZMod 2] Vec s ↦ φ (x j)) (hconj_j j (a j))
    simpa [MulAut.conj_apply, hinv_aff, hinv_aff_j, g] using hx_j.symm

/-- Remark `rmk:una_sola_somma` (`sec2_parall.tex` L130–133): combining `thm_coniugio_parallelo`
and `altAutGroup_conj_eq`, when `dim(W_{∘_j}) = s - 2`, the automorphism group `H_∘` is
conjugate in `GL(V, +)` to `H_{(∘_0, ..., ∘_0)}` for a single component operation `∘_0`. -/
theorem rmk_una_sola_somma {b s : ℕ}
    {T : Subgroup ((Fin b → Vec s) ≃ᵃ[ZMod 2] (Fin b → Vec s))}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    {Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    {hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j)}
    (hPar : IsParallelAltOpWith hT Tj hTj)
    (hDual : ∀ j : Fin b, IsDualTranslationSubgroup (hTj j))
    (hdim : ∀ j : Fin b, Module.finrank (ZMod 2) (weakKeySubspace (hTj j)) = s - 2)
    (T₀ : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s))
    (hT₀ : IsRegularElemAbelianTwoSubgroup T₀)
    (hDual₀ : IsDualTranslationSubgroup hT₀)
    (hdim₀ : Module.finrank (ZMod 2) (weakKeySubspace hT₀) = s - 2) :
    ∃ g : (Fin b → Vec s) ≃ₗ[ZMod 2] (Fin b → Vec s),
      altAutGroup hT =
        (altAutGroup (isRegularElemAbelianTwoSubgroup_parallelAltSubgroup
          (fun _ : Fin b ↦ T₀) (fun _ : Fin b ↦ hT₀))).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g, hg⟩ := thm_coniugio_parallelo (fun _ ↦ T₀) Tj (fun _ ↦ hT₀) hTj
    (fun _ ↦ hDual₀) hDual (fun _ ↦ hdim₀) hdim
  have hT_eq : T = parallelAltSubgroup Tj hTj := eq_parallelAltSubgroup_of_isParallelAltOpWith hPar
  refine ⟨g, ?_⟩
  exact altAutGroup_conj_eq g
    (isRegularElemAbelianTwoSubgroup_parallelAltSubgroup (fun _ ↦ T₀) (fun _ : Fin b ↦ hT₀)) hT
    (hT_eq.trans hg)

end Conjugation



end Papers.arxiv_2403_20059
