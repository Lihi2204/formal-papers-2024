module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Alvise Sommariva,
   Marco Vianello, "Unisolvence of random Kansa collocation by Thin-Plate Splines for the
   Poisson equation", arXiv:2403.06646 (v2), https://arxiv.org/abs/2403.06646v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.Logarithmic
public import Papers.arxiv_2403_06646.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Base Cases ($N = 2$ and $N = 3$) for Random TPS-Kansa Collocation

This module establishes the reference configuration product measure, bordered symmetric-corner
determinant expansion, entrywise analyticity of matrix determinants, and all seven small-$N$
($N = 2$ and $N = 3$) base cases of almost-sure nonsingularity for Thin-Plate Spline (TPS)
Kansa collocation matrices on planar domains with real-analytic boundary:

1. **Reference configuration measure**:
   - `domainConfigMeasure`: product of restricted 2D Lebesgue measures on $D.\Omega^n$ and
     restricted 1D Lebesgue measures on $(D.a, D.b)^m$, with `SigmaFinite` instance.
2. **Bordered determinant identity and determinant analyticity**:
   - `borderedMatrix` and `submatrixTail`: symmetric-corner bordering of a square matrix with
     diagonal zeros and corner weight $w$.
   - `det_bordered_eq_quadratic`: exact quadratic polynomial expansion of
     $\det(\mathrm{borderedMatrix}\,M_0\,w)$ in $w$ with leading coefficient
     $-\det(\mathrm{submatrixTail}\,M_0)$.
   - `analyticAt_det_of_entries`: entrywise real-analyticity implies real-analyticity of the
     determinant.
3. **All $N = 2$ base cases**:
   - `volume_singularConfigSet_two_zero` ($(n, m) = (2, 0)$)
   - `volume_singularConfigSet_one_one` ($(n, m) = (1, 1)$)
   - `volume_singularConfigSet_zero_two` ($(n, m) = (0, 2)$)
4. **All $N = 3$ base cases**:
   - `volume_singularConfigSet_three_zero` ($(n, m) = (3, 0)$)
   - `volume_singularConfigSet_zero_three` ($(n, m) = (0, 3)$)
   - `volume_singularConfigSet_two_one` ($(n, m) = (2, 1)$)
   - `volume_singularConfigSet_one_two` ($(n, m) = (1, 2)$)

## Main declarations

* `Papers.arxiv_2403_06646.domainConfigMeasure`
* `Papers.arxiv_2403_06646.borderedMatrix`, `Papers.arxiv_2403_06646.submatrixTail`,
  `Papers.arxiv_2403_06646.det_bordered_eq_quadratic`,
  `Papers.arxiv_2403_06646.analyticAt_det_of_entries`
* `Papers.arxiv_2403_06646.volume_singularConfigSet_two_zero`,
  `Papers.arxiv_2403_06646.volume_singularConfigSet_one_one`,
  `Papers.arxiv_2403_06646.volume_singularConfigSet_zero_two`
* `Papers.arxiv_2403_06646.volume_singularConfigSet_three_zero`,
  `Papers.arxiv_2403_06646.volume_singularConfigSet_zero_three`,
  `Papers.arxiv_2403_06646.volume_singularConfigSet_two_one`,
  `Papers.arxiv_2403_06646.volume_singularConfigSet_one_two`

## Source correspondence

`main.tex` (`arXiv:2403.06646v2`, Section 2, Theorem 1):
* Reference configuration measure and $N = 2$ base cases $(2, 0)$, $(0, 2)$, $(1, 1)$:
  `domainConfigMeasure`, `volume_singularConfigSet_two_zero`,
  `volume_singularConfigSet_zero_two`, `volume_singularConfigSet_one_one`.
* $N = 3$ base cases $(3, 0)$, $(0, 3)$, $(2, 1)$, $(1, 2)$ and bordered matrix quadratic
  expansion supporting the inductive step: `borderedMatrix`, `submatrixTail`,
  `det_bordered_eq_quadratic`, `analyticAt_det_of_entries`,
  `volume_singularConfigSet_three_zero`, `volume_singularConfigSet_zero_three`,
  `volume_singularConfigSet_two_one`, `volume_singularConfigSet_one_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2403_06646

/-! ### 1. Reference Configuration Product Measure -/

/-- The reference $\sigma$-finite Lebesgue product measure on
$(\mathbb{R}^2)^n \times \mathbb{R}^m$ restricted to $D.\Omega^n \times (D.a, D.b)^m$. -/
noncomputable def domainConfigMeasure (D : AnalyticBoundaryDomain) (n m : ℕ) :
    MeasureTheory.Measure ((Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ)) :=
  (MeasureTheory.Measure.pi fun _ : Fin n ↦ MeasureTheory.volume.restrict D.Ω).prod
    (MeasureTheory.Measure.pi fun _ : Fin m ↦ MeasureTheory.volume.restrict (Set.Ioo D.a D.b))

/-- Definitional formula for `domainConfigMeasure`. -/
theorem domainConfigMeasure_def (D : AnalyticBoundaryDomain) (n m : ℕ) :
    domainConfigMeasure D n m =
      (MeasureTheory.Measure.pi fun _ : Fin n ↦ MeasureTheory.volume.restrict D.Ω).prod
        (MeasureTheory.Measure.pi fun _ : Fin m ↦
          MeasureTheory.volume.restrict (Set.Ioo D.a D.b)) := rfl

/-- $\sigma$-finiteness instance for `domainConfigMeasure`. -/
instance (D : AnalyticBoundaryDomain) (n m : ℕ) :
    MeasureTheory.SigmaFinite (domainConfigMeasure D n m) := by
  rw [domainConfigMeasure_def]
  infer_instance

/-! ### 2. Bordered Determinant Identity and Entrywise Determinant Analyticity -/

/-- Bordering a $(k + 2) \times (k + 2)$ real matrix by setting the $(0, 0)$ and $(1, 1)$
diagonal entries to $0$, the $(0, 1)$ and $(1, 0)$ off-diagonal corner entries to $w$, and
preserving all remaining entries of $M_0$. -/
def borderedMatrix {k : ℕ} (M₀ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (w : ℝ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then w
    else M₀ i j

/-- Definitional entry formula for `borderedMatrix`. -/
theorem borderedMatrix_apply {k : ℕ} (M₀ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (w : ℝ)
    (i j : Fin (k + 2)) :
    borderedMatrix M₀ w i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 0
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then w
      else M₀ i j := rfl

/-- The $(0, 0)$ entry of `borderedMatrix M₀ w` is $0$. -/
@[simp]
theorem borderedMatrix_zero_zero {k : ℕ} (M₀ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (w : ℝ) :
    borderedMatrix M₀ w 0 0 = 0 := by
  simp [borderedMatrix_apply]

/-- The $(1, 1)$ entry of `borderedMatrix M₀ w` is $0$. -/
@[simp]
theorem borderedMatrix_one_one {k : ℕ} (M₀ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (w : ℝ) :
    borderedMatrix M₀ w 1 1 = 0 := by
  simp [borderedMatrix_apply]

/-- The $(0, 1)$ entry of `borderedMatrix M₀ w` is $w$. -/
@[simp]
theorem borderedMatrix_zero_one {k : ℕ} (M₀ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (w : ℝ) :
    borderedMatrix M₀ w 0 1 = w := by
  simp [borderedMatrix_apply, Fin.zero_ne_one.symm]

/-- The $(1, 0)$ entry of `borderedMatrix M₀ w` is $w$. -/
@[simp]
theorem borderedMatrix_one_zero {k : ℕ} (M₀ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (w : ℝ) :
    borderedMatrix M₀ w 1 0 = w := by
  simp [borderedMatrix_apply, Fin.zero_ne_one.symm]

/-- Entries of `borderedMatrix M₀ w` in column $j + 2$ agree with $M_0$. -/
@[simp]
theorem borderedMatrix_succ_succ_right {k : ℕ} (M₀ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (w : ℝ) (i : Fin (k + 2)) (j : Fin k) :
    borderedMatrix M₀ w i j.succ.succ = M₀ i j.succ.succ := by
  have h0 : j.succ.succ ≠ 0 := Fin.succ_ne_zero _
  have h1 : j.succ.succ ≠ 1 := fun h ↦ Fin.succ_ne_zero _ (Fin.succ_inj.mp h)
  simp [borderedMatrix_apply, h0, h1]

/-- Entries of `borderedMatrix M₀ w` in row $i + 2$ agree with $M_0$. -/
@[simp]
theorem borderedMatrix_succ_succ_left {k : ℕ} (M₀ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (w : ℝ) (i : Fin k) (j : Fin (k + 2)) :
    borderedMatrix M₀ w i.succ.succ j = M₀ i.succ.succ j := by
  have h0 : i.succ.succ ≠ 0 := Fin.succ_ne_zero _
  have h1 : i.succ.succ ≠ 1 := fun h ↦ Fin.succ_ne_zero _ (Fin.succ_inj.mp h)
  simp [borderedMatrix_apply, h0, h1]

/-- The trailing $k \times k$ principal submatrix of a $(k + 2) \times (k + 2)$ matrix,
obtained by deleting rows and columns $0$ and $1$. -/
def submatrixTail {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)

/-- Entry formula for `submatrixTail`. -/
@[simp]
theorem submatrixTail_apply {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (i j : Fin k) :
    submatrixTail M i j = M i.succ.succ j.succ.succ := rfl

private lemma borderedMatrix_col_zero_of_ne_one {k : ℕ}
    (M₀ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (w : ℝ) {i : Fin (k + 2)} (hi : i ≠ 1) :
    borderedMatrix M₀ w i 0 = borderedMatrix M₀ 0 i 0 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · simp [borderedMatrix_apply, hi, hi0]

private lemma borderedMatrix_col_one_of_ne_zero {k : ℕ}
    (M₀ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (w : ℝ) {i : Fin (k + 2)} (hi : i ≠ 0) :
    borderedMatrix M₀ w i 1 = borderedMatrix M₀ 0 i 1 := by
  rcases eq_or_ne i 1 with rfl | hi1
  · simp
  · simp [borderedMatrix_apply, hi, hi1]

private def shiftTailPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 2)) where
  toFun := Fin.cases 0 (Fin.cases 1 fun j ↦ (τ j).succ.succ)
  invFun := Fin.cases 0 (Fin.cases 1 fun j ↦ (τ.symm j).succ.succ)
  left_inv := Fin.cases rfl (Fin.cases rfl fun j ↦ by simp)
  right_inv := Fin.cases rfl (Fin.cases rfl fun j ↦ by simp)

private lemma shiftTailPerm_zero {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    shiftTailPerm τ 0 = 0 := rfl

private lemma shiftTailPerm_one {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    shiftTailPerm τ 1 = 1 := rfl

private lemma shiftTailPerm_succ_succ {k : ℕ} (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    shiftTailPerm τ j.succ.succ = (τ j).succ.succ := rfl

private lemma shiftTailPerm_mul {k : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin k)) :
    shiftTailPerm (τ₁ * τ₂) = shiftTailPerm τ₁ * shiftTailPerm τ₂ := by
  ext i
  refine Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_) i
  · simp [shiftTailPerm_zero]
  · simp [shiftTailPerm_one]
  · simp [shiftTailPerm_succ_succ]

private lemma shiftTailPerm_swap {k : ℕ} (a b : Fin k) :
    shiftTailPerm (Equiv.swap a b) = Equiv.swap a.succ.succ b.succ.succ := by
  ext i
  refine Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_) i
  · have ha : (0 : Fin (k + 2)) ≠ a.succ.succ := (Fin.succ_ne_zero _).symm
    have hb : (0 : Fin (k + 2)) ≠ b.succ.succ := (Fin.succ_ne_zero _).symm
    simp [shiftTailPerm_zero, Equiv.swap_apply_of_ne_of_ne ha hb]
  · have ha : (1 : Fin (k + 2)) ≠ a.succ.succ := fun h ↦ Fin.succ_ne_zero _ (Fin.succ_inj.mp h.symm)
    have hb : (1 : Fin (k + 2)) ≠ b.succ.succ := fun h ↦ Fin.succ_ne_zero _ (Fin.succ_inj.mp h.symm)
    simp [shiftTailPerm_one, Equiv.swap_apply_of_ne_of_ne ha hb]
  · rw [shiftTailPerm_succ_succ]
    rcases eq_or_ne j a with rfl | hja
    · simp
    · rcases eq_or_ne j b with rfl | hjb
      · simp
      · have h1 : j.succ.succ ≠ a.succ.succ := fun h ↦ hja (Fin.succ_inj.mp (Fin.succ_inj.mp h))
        have h2 : j.succ.succ ≠ b.succ.succ := fun h ↦ hjb (Fin.succ_inj.mp (Fin.succ_inj.mp h))
        simp [Equiv.swap_apply_of_ne_of_ne hja hjb, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma sign_shiftTailPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (shiftTailPerm τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : shiftTailPerm (1 : Equiv.Perm (Fin k)) = 1 := by
      ext i
      refine Fin.cases rfl (Fin.cases rfl fun j ↦ ?_) i
      simp [shiftTailPerm_succ_succ]
    simp [h1]
  | swap_mul τ a b hab ih =>
    have hab' : a.succ.succ ≠ b.succ.succ := fun h ↦ hab (Fin.succ_inj.mp (Fin.succ_inj.mp h))
    rw [shiftTailPerm_mul, map_mul, map_mul, ih, shiftTailPerm_swap,
      Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hab']

private def swapZeroOneShiftPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 2)) :=
  Equiv.swap 0 1 * shiftTailPerm τ

private lemma swapZeroOneShiftPerm_zero {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    swapZeroOneShiftPerm τ 0 = 1 := by
  simp [swapZeroOneShiftPerm, shiftTailPerm_zero]

private lemma swapZeroOneShiftPerm_one {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    swapZeroOneShiftPerm τ 1 = 0 := by
  simp [swapZeroOneShiftPerm, shiftTailPerm_one]

private lemma swapZeroOneShiftPerm_succ_succ {k : ℕ} (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    swapZeroOneShiftPerm τ j.succ.succ = (τ j).succ.succ := by
  have h0 : (τ j).succ.succ ≠ 0 := Fin.succ_ne_zero _
  have h1 : (τ j).succ.succ ≠ 1 := fun h ↦ Fin.succ_ne_zero _ (Fin.succ_inj.mp h)
  simp [swapZeroOneShiftPerm, shiftTailPerm_succ_succ, Equiv.swap_apply_of_ne_of_ne h0 h1]

private lemma sign_swapZeroOneShiftPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (swapZeroOneShiftPerm τ) = -Equiv.Perm.sign τ := by
  rw [swapZeroOneShiftPerm, map_mul, Equiv.Perm.sign_swap Fin.zero_ne_one, sign_shiftTailPerm,
    neg_one_mul]

private def dropTwo {k : ℕ} (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) : Fin k :=
  ⟨i.val - 2, by
    have hlt := i.isLt
    have hv0 : i.val ≠ 0 := Fin.val_ne_of_ne h0
    have hv1 : i.val ≠ 1 := Fin.val_ne_of_ne h1
    omega⟩

private lemma succ_succ_dropTwo {k : ℕ} (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (dropTwo i h0 h1).succ.succ = i := by
  ext
  have hv0 : i.val ≠ 0 := Fin.val_ne_of_ne h0
  have hv1 : i.val ≠ 1 := Fin.val_ne_of_ne h1
  simp [dropTwo]
  omega

private lemma dropTwo_succ_succ {k : ℕ} (j : Fin k) (h0 : j.succ.succ ≠ 0)
    (h1 : j.succ.succ ≠ 1) :
    dropTwo j.succ.succ h0 h1 = j := by
  ext
  simp [dropTwo]

private lemma dropTwo_eq {k : ℕ} {i : Fin (k + 2)} {h0 : i ≠ 0} {h1 : i ≠ 1} {j : Fin k}
    (hij : i = j.succ.succ) : dropTwo i h0 h1 = j := by
  subst hij
  exact dropTwo_succ_succ j h0 h1

private def unshiftTailPerm {k : ℕ} (σ : Equiv.Perm (Fin (k + 2)))
    (h0 : σ 0 = 1) (h1 : σ 1 = 0) : Equiv.Perm (Fin k) where
  toFun j := dropTwo (σ j.succ.succ)
    (fun h ↦ absurd (σ.injective (h.trans h1.symm))
      (fun hs ↦ Fin.succ_ne_zero _ (Fin.succ_inj.mp hs)))
    (fun h ↦ absurd (σ.injective (h.trans h0.symm)) (Fin.succ_ne_zero _))
  invFun j := dropTwo (σ.symm j.succ.succ)
    (fun h ↦ absurd (σ.symm.injective (h.trans (σ.symm_apply_eq.mpr h0.symm).symm))
      (fun hs ↦ Fin.succ_ne_zero _ (Fin.succ_inj.mp hs)))
    (fun h ↦ absurd (σ.symm.injective (h.trans (σ.symm_apply_eq.mpr h1.symm).symm))
      (Fin.succ_ne_zero _))
  left_inv j := by
    dsimp only
    exact dropTwo_eq (σ.symm_apply_eq.mpr (succ_succ_dropTwo (σ j.succ.succ) _ _))
  right_inv j := by
    dsimp only
    exact dropTwo_eq ((Equiv.eq_symm_apply σ).mp (succ_succ_dropTwo (σ.symm j.succ.succ) _ _))

private lemma unshiftTailPerm_succ_succ {k : ℕ} (σ : Equiv.Perm (Fin (k + 2)))
    (h0 : σ 0 = 1) (h1 : σ 1 = 0) (j : Fin k) :
    (unshiftTailPerm σ h0 h1 j).succ.succ = σ j.succ.succ := by
  apply succ_succ_dropTwo
  · exact fun h ↦ absurd (σ.injective (h.trans h1.symm))
      (fun hs ↦ Fin.succ_ne_zero _ (Fin.succ_inj.mp hs))
  · exact fun h ↦ absurd (σ.injective (h.trans h0.symm)) (Fin.succ_ne_zero _)

private lemma swapZeroOneShiftPerm_unshiftTailPerm {k : ℕ} (σ : Equiv.Perm (Fin (k + 2)))
    (h0 : σ 0 = 1) (h1 : σ 1 = 0) :
    swapZeroOneShiftPerm (unshiftTailPerm σ h0 h1) = σ := by
  apply Equiv.Perm.ext
  intro i
  refine Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_) i
  · rw [swapZeroOneShiftPerm_zero, h0]
  · exact (swapZeroOneShiftPerm_one _).trans h1.symm
  · rw [swapZeroOneShiftPerm_succ_succ]
    exact unshiftTailPerm_succ_succ σ h0 h1 j

private lemma unshiftTailPerm_swapZeroOneShiftPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    unshiftTailPerm (swapZeroOneShiftPerm τ)
      (swapZeroOneShiftPerm_zero τ) (swapZeroOneShiftPerm_one τ) = τ := by
  apply Equiv.Perm.ext
  intro j
  apply dropTwo_eq (swapZeroOneShiftPerm_succ_succ τ j)
  · rw [swapZeroOneShiftPerm_succ_succ]
    exact Fin.succ_ne_zero _
  · rw [swapZeroOneShiftPerm_succ_succ]
    exact fun h ↦ Fin.succ_ne_zero _ (Fin.succ_inj.mp h)

private lemma fin_add_two_univ_prod {k : ℕ} (f : Fin (k + 2) → ℝ) :
    (∏ i : Fin (k + 2), f i) = f 0 * f 1 * ∏ j : Fin k, f j.succ.succ := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_assoc]
  rfl

/-- Quadratic polynomial identity for the determinant of a symmetric-corner bordered matrix
`borderedMatrix M₀ w`. -/
theorem det_bordered_eq_quadratic {k : ℕ}
    (M₀ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (w : ℝ) :
    (borderedMatrix M₀ w).det =
      -(submatrixTail M₀).det * w ^ 2 +
        ((borderedMatrix M₀ 1).det - (borderedMatrix M₀ (-1)).det) / 2 * w +
        (borderedMatrix M₀ 0).det := by
  classical
  let T : Equiv.Perm (Fin (k + 2)) → ℝ → ℝ := fun σ x ↦
    (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (k + 2), borderedMatrix M₀ x (σ i) i
  have hdet_eq : ∀ x : ℝ, (borderedMatrix M₀ x).det = ∑ σ : Equiv.Perm (Fin (k + 2)), T σ x := by
    intro x
    rw [Matrix.det_apply']
  have hquad_term : ∀ σ : Equiv.Perm (Fin (k + 2)),
      T σ w - (((T σ 1 - T σ (-1)) / 2) * w + T σ 0) =
        if σ 0 = 1 ∧ σ 1 = 0 then
          (Equiv.Perm.sign σ : ℝ) * (∏ j : Fin k, M₀ (σ j.succ.succ) j.succ.succ) * w ^ 2
        else 0 := by
    intro σ
    let tailProd : ℝ := ∏ j : Fin k, M₀ (σ j.succ.succ) j.succ.succ
    have hT_expand : ∀ x : ℝ,
        T σ x = (Equiv.Perm.sign σ : ℝ) *
          (borderedMatrix M₀ x (σ 0) 0 * borderedMatrix M₀ x (σ 1) 1 * tailProd) := by
      intro x
      dsimp only [T]
      rw [fin_add_two_univ_prod]
      congr 2
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact borderedMatrix_succ_succ_right M₀ x (σ j.succ.succ) j
    by_cases h01 : σ 0 = 1 ∧ σ 1 = 0
    · simp only [h01, and_self, ↓reduceIte]
      have hTx : ∀ x : ℝ, T σ x = (Equiv.Perm.sign σ : ℝ) * tailProd * x ^ 2 := by
        intro x
        rw [hT_expand x, h01.1, h01.2, borderedMatrix_one_zero, borderedMatrix_zero_one]
        ring
      rw [hTx w, hTx 1, hTx (-1), hTx 0]
      ring
    · simp only [h01, ↓reduceIte]
      have haff : ∃ a b : ℝ, ∀ x : ℝ, T σ x = a * x + b := by
        by_cases hσ0 : σ 0 = 1
        · have hσ1 : σ 1 ≠ 0 := fun h ↦ h01 ⟨hσ0, h⟩
          refine ⟨(Equiv.Perm.sign σ : ℝ) * borderedMatrix M₀ 0 (σ 1) 1 * tailProd, 0, fun x ↦ ?_⟩
          rw [hT_expand x, hσ0, borderedMatrix_one_zero,
            borderedMatrix_col_one_of_ne_zero M₀ x hσ1]
          ring
        · have hc0 : ∀ x : ℝ, borderedMatrix M₀ x (σ 0) 0 = borderedMatrix M₀ 0 (σ 0) 0 :=
            fun x ↦ borderedMatrix_col_zero_of_ne_one M₀ x hσ0
          by_cases hσ1 : σ 1 = 0
          · refine ⟨(Equiv.Perm.sign σ : ℝ) * borderedMatrix M₀ 0 (σ 0) 0 * tailProd, 0,
              fun x ↦ ?_⟩
            rw [hT_expand x, hc0 x, hσ1, borderedMatrix_zero_one]
            ring
          · refine ⟨0, (Equiv.Perm.sign σ : ℝ) * borderedMatrix M₀ 0 (σ 0) 0 *
              borderedMatrix M₀ 0 (σ 1) 1 * tailProd, fun x ↦ ?_⟩
            rw [hT_expand x, hc0 x, borderedMatrix_col_one_of_ne_zero M₀ x hσ1]
            ring
      obtain ⟨a, b, hab⟩ := haff
      rw [hab w, hab 1, hab (-1), hab 0]
      ring
  have hsum_diff :
      (borderedMatrix M₀ w).det -
        (((borderedMatrix M₀ 1).det - (borderedMatrix M₀ (-1)).det) / 2 * w +
          (borderedMatrix M₀ 0).det) =
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 2)) ↦ σ 0 = 1 ∧ σ 1 = 0),
        (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin k, M₀ (σ j.succ.succ) j.succ.succ) * w ^ 2 := by
    rw [hdet_eq w, hdet_eq 1, hdet_eq (-1), hdet_eq 0]
    have hlin :
        (∑ σ : Equiv.Perm (Fin (k + 2)), T σ w) -
          (((∑ σ : Equiv.Perm (Fin (k + 2)), T σ 1) -
            (∑ σ : Equiv.Perm (Fin (k + 2)), T σ (-1))) / 2 * w +
            ∑ σ : Equiv.Perm (Fin (k + 2)), T σ 0) =
          ∑ σ : Equiv.Perm (Fin (k + 2)),
            (T σ w - (((T σ 1 - T σ (-1)) / 2) * w + T σ 0)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
    rw [hlin]
    simp_rw [hquad_term, ← Finset.sum_filter, ← Finset.sum_mul]
  have hsum_tail :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 2)) ↦ σ 0 = 1 ∧ σ 1 = 0),
        (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin k, M₀ (σ j.succ.succ) j.succ.succ) =
      -(submatrixTail M₀).det := by
    rw [Matrix.det_apply', ← Finset.sum_neg_distrib]
    refine Finset.sum_bij'
      (fun σ hσ ↦ unshiftTailPerm σ (Finset.mem_filter.mp hσ).2.1
        (Finset.mem_filter.mp hσ).2.2)
      (fun τ _ ↦ swapZeroOneShiftPerm τ)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun τ _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, swapZeroOneShiftPerm_zero τ, swapZeroOneShiftPerm_one τ⟩)
      (fun σ hσ ↦ swapZeroOneShiftPerm_unshiftTailPerm σ
        (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2)
      (fun τ _ ↦ unshiftTailPerm_swapZeroOneShiftPerm τ)
      (fun σ hσ ↦ ?_)
    have hσ0 := (Finset.mem_filter.mp hσ).2.1
    have hσ1 := (Finset.mem_filter.mp hσ).2.2
    let τ := unshiftTailPerm σ hσ0 hσ1
    have hsign : (Equiv.Perm.sign σ : ℝ) = -(Equiv.Perm.sign τ : ℝ) := by
      have hsw := swapZeroOneShiftPerm_unshiftTailPerm σ hσ0 hσ1
      conv_lhs => rw [← hsw]
      rw [sign_swapZeroOneShiftPerm, Units.val_neg, Int.cast_neg]
    have hprod : (∏ j : Fin k, M₀ (σ j.succ.succ) j.succ.succ) =
        ∏ j : Fin k, submatrixTail M₀ (τ j) j := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [submatrixTail_apply]
      exact congrArg (fun x ↦ M₀ x j.succ.succ) (unshiftTailPerm_succ_succ σ hσ0 hσ1 j).symm
    rw [hsign, hprod]
    dsimp only [τ]
    ring
  rw [hsum_tail] at hsum_diff
  linear_combination hsum_diff

/-- Entrywise real-analyticity at $x_0$ implies real-analyticity of the matrix determinant at
$x_0$. -/
theorem analyticAt_det_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : E → Matrix ι ι ℝ} {x₀ : E}
    (hM : ∀ i j, AnalyticAt ℝ (fun x ↦ M x i j) x₀) :
    AnalyticAt ℝ (fun x ↦ (M x).det) x₀ := by
  classical
  have hfun : (fun x ↦ (M x).det) =
      ∑ σ : Equiv.Perm ι, (fun _ : E ↦ (Equiv.Perm.sign σ : ℝ)) *
        ∏ i : ι, fun x ↦ M x (σ i) i := by
    ext x
    simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [hfun]
  exact Finset.analyticAt_sum Finset.univ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_prod Finset.univ fun i _ ↦ hM (σ i) i)

/-! ### 3. Measure, Analyticity, and Determinant Helpers for Base Cases -/

private noncomputable def unitVec0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

private lemma norm_unitVec0 : ‖unitVec0‖ = 1 := by
  simp [unitVec0]

private lemma unitVec0_ne_zero : unitVec0 ≠ 0 := by
  intro h
  have hn := norm_unitVec0
  simp [h] at hn

private lemma add_smul_unitVec0_ne (Q : EuclideanSpace ℝ (Fin 2)) {h : ℝ} (hh : 0 < h) :
    Q + h • unitVec0 ≠ Q := by
  intro heq
  have hsm : h • unitVec0 = 0 := add_left_cancel (heq.trans (add_zero Q).symm)
  rcases smul_eq_zero.mp hsm with rfl | hv
  · exact lt_irrefl 0 hh
  · exact unitVec0_ne_zero hv

private lemma norm_add_smul_unitVec0_sub (Q : EuclideanSpace ℝ (Fin 2)) {h : ℝ} (hh : 0 < h) :
    ‖(Q + h • unitVec0) - Q‖ = h := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh, norm_unitVec0, mul_one]

private lemma tpsKernel_add_smul_unitVec0 (ν : ℕ) (Q : EuclideanSpace ℝ (Fin 2))
    {h : ℝ} (hh : 0 < h) :
    tpsKernel ν (Q + h • unitVec0) Q = h ^ (2 * ν) * Real.log h := by
  rw [tpsKernel_apply, norm_add_smul_unitVec0_sub Q hh]

private lemma tpsLaplacianKernel_add_smul_unitVec0 (ν : ℕ) (Q : EuclideanSpace ℝ (Fin 2))
    {h : ℝ} (hh : 0 < h) :
    tpsLaplacianKernel ν (Q + h • unitVec0) Q =
      4 * (ν : ℝ) * h ^ (2 * (ν - 1)) * ((ν : ℝ) * Real.log h + 1) := by
  rw [tpsLaplacianKernel_of_ne ν (add_smul_unitVec0_ne Q hh), norm_add_smul_unitVec0_sub Q hh]

private lemma add_smul_unitVec0_ne_of_lt_norm {Q₀ Q₁ : EuclideanSpace ℝ (Fin 2)}
    {h : ℝ} (hpos : 0 ≤ h) (hh : h < ‖Q₀ - Q₁‖) :
    Q₀ + h • unitVec0 ≠ Q₁ := by
  intro heq
  have hnorm : ‖Q₀ - Q₁‖ ≤ h := by
    calc ‖Q₀ - Q₁‖ = ‖(Q₀ + h • unitVec0) - Q₁ - h • unitVec0‖ := by
          congr 1; module
      _ = ‖(-h) • unitVec0‖ := by rw [heq, sub_self, zero_sub, neg_smul]
      _ = |(-h)| * ‖unitVec0‖ := norm_smul _ _
      _ ≤ h := by rw [abs_neg, abs_of_nonneg hpos, norm_unitVec0, mul_one]
  linarith

private lemma measurable_tpsKernel_comp {α : Type*} [MeasurableSpace α] (ν : ℕ)
    {f₁ f₂ : α → EuclideanSpace ℝ (Fin 2)} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun x ↦ tpsKernel ν (f₁ x) (f₂ x)) := by
  have hfun : (fun x ↦ tpsKernel ν (f₁ x) (f₂ x)) =
      fun x ↦ ‖f₁ x - f₂ x‖ ^ (2 * ν) * Real.log ‖f₁ x - f₂ x‖ := by
    ext x; exact tpsKernel_apply ν _ _
  rw [hfun]
  fun_prop

private lemma measurableSet_config_cross (D : AnalyticBoundaryDomain) (ν n m : ℕ)
    {f₁ f₂ g₁ g₂ : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) →
      EuclideanSpace ℝ (Fin 2)}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    MeasurableSet {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) |
      (∀ i, pt.1 i ∈ D.Ω) ∧ (∀ h, pt.2 h ∈ Set.Ioo D.a D.b) ∧
        tpsKernel ν (f₁ pt) (g₁ pt) * tpsLaplacianKernel ν (f₂ pt) (g₂ pt) +
          tpsKernel ν (f₂ pt) (g₂ pt) * tpsLaplacianKernel ν (f₁ pt) (g₁ pt) = 0} := by
  have h1 : MeasurableSet
      {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) | ∀ i, pt.1 i ∈ D.Ω} := by
    rw [show {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) | ∀ i, pt.1 i ∈ D.Ω} =
        ⋂ i : Fin n, (fun pt ↦ pt.1 i) ⁻¹' D.Ω by ext pt; simp]
    exact MeasurableSet.iInter fun i ↦
      D.isOpen_Ω.measurableSet.preimage ((measurable_pi_apply i).comp measurable_fst)
  have h2 : MeasurableSet
      {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) | ∀ h, pt.2 h ∈ Set.Ioo D.a D.b} := by
    rw [show {pt : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m → ℝ) |
        ∀ h, pt.2 h ∈ Set.Ioo D.a D.b} =
        ⋂ h : Fin m, (fun pt ↦ pt.2 h) ⁻¹' Set.Ioo D.a D.b by ext pt; simp]
    exact MeasurableSet.iInter fun h ↦
      measurableSet_Ioo.preimage ((measurable_pi_apply h).comp measurable_snd)
  have hcr : Measurable (fun pt ↦
      tpsKernel ν (f₁ pt) (g₁ pt) * tpsLaplacianKernel ν (f₂ pt) (g₂ pt) +
        tpsKernel ν (f₂ pt) (g₂ pt) * tpsLaplacianKernel ν (f₁ pt) (g₁ pt)) :=
    ((measurable_tpsKernel_comp ν hf₁ hg₁).mul
      ((measurable_tpsLaplacianKernel ν).comp (hf₂.prodMk hg₂))).add
      ((measurable_tpsKernel_comp ν hf₂ hg₂).mul
      ((measurable_tpsLaplacianKernel ν).comp (hf₁.prodMk hg₁)))
  exact h1.inter (h2.inter ((measurableSet_singleton (0 : ℝ)).preimage hcr))

private lemma isConnected_univ_sdiff_finite (T : Set (EuclideanSpace ℝ (Fin 2))) (hT : T.Finite) :
    IsConnected (Set.univ \ T) :=
  isConnected_open_sdiff_finite (by simp : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
    isOpen_univ isConnected_univ hT

private lemma measure_Ω_eq_zero_of_analyticOnNhd_univ_sdiff
    (D : AnalyticBoundaryDomain)
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hT : T.Finite)
    (hdisj : ∀ P ∈ D.Ω, P ∉ T)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : AnalyticOnNhd ℝ F (Set.univ \ T))
    (hne : ∃ P₀ ∈ Set.univ \ T, F P₀ ≠ 0) :
    MeasureTheory.volume {P ∈ D.Ω | F P = 0} = 0 := by
  have hΩ_ne : ∃ P ∈ D.Ω, F P ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨x₀, hx₀⟩ := D.isConnected_Ω.nonempty
    have hev : F =ᶠ[𝓝 x₀] 0 := by
      filter_upwards [D.isOpen_Ω.mem_nhds hx₀] with P hP
      exact hall P hP
    have hconn := (isConnected_univ_sdiff_finite T hT).isPreconnected
    have heqOn := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hconn ⟨trivial, hdisj x₀ hx₀⟩ hev
    obtain ⟨P₀, hP₀, hFP₀⟩ := hne
    exact hFP₀ (heqOn hP₀)
  obtain ⟨P, hP, hFP⟩ := hΩ_ne
  have hF_Ω : AnalyticOnNhd ℝ F (D.Ω \ ∅) := by
    rw [Set.sdiff_empty]
    exact hF.mono fun x hx ↦ ⟨trivial, hdisj x hx⟩
  exact hF_Ω.measure_setOf_eq_zero_sdiff_finite
    (by simp : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
    D.isOpen_Ω D.isConnected_Ω Set.finite_empty ⟨P, ⟨hP, notMem_empty P⟩, hFP⟩

private lemma restrict_Ω_measure_eq_zero (D : AnalyticBoundaryDomain)
    {P : EuclideanSpace ℝ (Fin 2) → Prop}
    (hvol : MeasureTheory.volume {x ∈ D.Ω | P x} = 0) :
    (MeasureTheory.volume.restrict D.Ω) {x | P x} = 0 := by
  rw [MeasureTheory.Measure.restrict_apply' D.isOpen_Ω.measurableSet, Set.inter_comm]
  exact hvol

private lemma restrict_Ioo_measure_eq_zero (D : AnalyticBoundaryDomain)
    {P : ℝ → Prop}
    (hvol : MeasureTheory.volume {t ∈ Set.Ioo D.a D.b | P t} = 0) :
    (MeasureTheory.volume.restrict (Set.Ioo D.a D.b)) {t | P t} = 0 := by
  rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm]
  exact hvol

private lemma eq_zero_at_zero_of_tps_cross_eq_zero
    {ν : ℕ} (hν : 1 ≤ ν) (Q : EuclideanSpace ℝ (Fin 2))
    {φ ψ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0) (hψ : AnalyticAt ℝ ψ 0)
    {ε : ℝ} (hε : 0 < ε)
    (hvan : ∀ h ∈ Set.Ioo (0 : ℝ) ε,
      φ h * tpsLaplacianKernel ν (Q + h • unitVec0) Q +
        tpsKernel ν (Q + h • unitVec0) Q * ψ h = 0) :
    φ 0 = 0 := by
  let P : ℕ → ℝ → ℝ
    | 0 => fun h ↦ 4 * (ν : ℝ) * h ^ (2 * (ν - 1)) * φ h
    | 1 => fun h ↦ 4 * (ν : ℝ) ^ 2 * h ^ (2 * (ν - 1)) * φ h + h ^ (2 * ν) * ψ h
    | _ + 2 => 0
  have hP : ∀ j ≤ 1, AnalyticAt ℝ (P j) 0 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact ((analyticAt_const.mul (analyticAt_id.pow _)).mul hφ)
    · exact ((analyticAt_const.mul (analyticAt_id.pow _)).mul hφ).add
        ((analyticAt_id.pow _).mul hψ)
  have hsum : ∀ h ∈ Set.Ioo (0 : ℝ) ε,
      ∑ j ∈ Finset.range 2, P j h * Real.log h ^ j = 0 := by
    intro h hh
    have hvan_h := hvan h hh
    rw [tpsKernel_add_smul_unitVec0 ν Q hh.1,
      tpsLaplacianKernel_add_smul_unitVec0 ν Q hh.1] at hvan_h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one, P]
    linear_combination hvan_h
  have hP1 : P 1 =ᶠ[𝓝 0] 0 :=
    AnalyticAt.eventuallyEq_zero_of_sum_log_pow_eq_zero hP hε hsum 1 le_rfl
  have hquot_ev : (fun h : ℝ ↦ 4 * (ν : ℝ) ^ 2 * φ h + h ^ 2 * ψ h) =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [nhdsWithin_le_nhds hP1, self_mem_nhdsWithin] with h hh hpos
    have hpos' : 0 < h := hpos
    have hp0 : h ^ (2 * (ν - 1)) ≠ 0 := pow_ne_zero _ hpos'.ne'
    have hpow : h ^ (2 * ν) = h ^ (2 * (ν - 1)) * h ^ 2 := by
      have hexp : 2 * ν = 2 * (ν - 1) + 2 := by omega
      rw [hexp, pow_add]
    have hP1h : 4 * (ν : ℝ) ^ 2 * h ^ (2 * (ν - 1)) * φ h + h ^ (2 * ν) * ψ h = 0 := hh
    rw [hpow] at hP1h
    have hmul : h ^ (2 * (ν - 1)) * (4 * (ν : ℝ) ^ 2 * φ h + h ^ 2 * ψ h) = 0 := by
      linear_combination hP1h
    exact (mul_eq_zero.mp hmul).resolve_left hp0
  have hlim1 : Tendsto (fun h : ℝ ↦ 4 * (ν : ℝ) ^ 2 * φ h + h ^ 2 * ψ h)
      (𝓝[>] 0) (𝓝 (4 * (ν : ℝ) ^ 2 * φ 0 + (0 : ℝ) ^ 2 * ψ 0)) :=
    ((tendsto_const_nhds.mul hφ.continuousAt.continuousWithinAt).add
      ((continuousAt_id.pow 2).continuousWithinAt.mul hψ.continuousAt.continuousWithinAt))
  have hlim0 : Tendsto (fun h : ℝ ↦ 4 * (ν : ℝ) ^ 2 * φ h + h ^ 2 * ψ h)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' hquot_ev.symm
  have heq0 := tendsto_nhds_unique hlim1 hlim0
  have hν_ne : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h4ν_ne : 4 * (ν : ℝ) ^ 2 ≠ 0 := by positivity
  exact (mul_eq_zero.mp (by linear_combination heq0)).resolve_left h4ν_ne

private lemma prod_null_of_ae_snd_slice_null
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β}
    [MeasureTheory.SigmaFinite μ] [MeasureTheory.SigmaFinite ν]
    {E : Set (α × β)} (hE : MeasurableSet E)
    (hslice : ∀ᵐ y ∂ν, μ {x | (x, y) ∈ E} = 0) :
    (μ.prod ν) E = 0 := by
  have hswap : (μ.prod ν) E = (ν.prod μ) (Prod.swap ⁻¹' E) := by
    rw [← MeasureTheory.Measure.prod_swap,
      MeasureTheory.Measure.map_apply measurable_swap hE]
  rw [hswap]
  exact MeasureTheory.Measure.prod_null_of_ae_slice_null
    (hE.preimage measurable_swap) hslice

private lemma measure_pi_one_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ]
    {S : Set α} (hS : μ S = 0) :
    (MeasureTheory.Measure.pi fun _ : Fin 1 ↦ μ) {x : Fin 1 → α | x 0 ∈ S} = 0 := by
  have heq : {x : Fin 1 → α | x 0 ∈ S} = Set.univ.pi fun _ : Fin 1 ↦ S := by
    ext x
    simp [Fin.forall_fin_one]
  rw [heq, MeasureTheory.Measure.pi_pi]
  simp [hS]

private lemma measure_pi_two_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ]
    (R : α → α → Prop)
    (hR : MeasurableSet {x : Fin 2 → α | R (x 0) (x 1)})
    (hslice : ∀ᵐ x₀ ∂μ, μ {x₁ | R x₀ x₁} = 0) :
    (MeasureTheory.Measure.pi fun _ : Fin 2 ↦ μ) {x : Fin 2 → α | R (x 0) (x 1)} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ α) 0
  let E : Set (α × (Fin 1 → α)) := {p | R p.1 (p.2 0)}
  have heq : {x : Fin 2 → α | R (x 0) (x 1)} = e ⁻¹' E := by
    ext x
    simp [e, E]
    rfl
  rw [heq]
  refine (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ μ) 0).preimage_null
    (s := E) ?_
  have hE_meas : MeasurableSet E := by
    have heq' : E = e.symm ⁻¹' {x : Fin 2 → α | R (x 0) (x 1)} := by
      ext p
      simp [e, E]
    rw [heq']
    exact hR.preimage e.symm.measurable
  refine MeasureTheory.Measure.prod_null_of_ae_slice_null hE_meas ?_
  filter_upwards [hslice] with x₀ hx₀
  exact measure_pi_one_eq_zero hx₀

private lemma measure_pi_three_symm_kernel_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ]
    (U : Set α) (K : α → α → ℝ)
    (hE : (MeasureTheory.Measure.pi fun _ : Fin 2 ↦ μ)
      {q : Fin 2 → α | (∀ i, q i ∈ U) ∧ K (q 0) (q 1) = 0} = 0) :
    (MeasureTheory.Measure.pi fun _ : Fin 3 ↦ μ)
      {p : Fin 3 → α | (∀ i, p i ∈ U) ∧ 2 * K (p 0) (p 1) * K (p 0) (p 2) * K (p 1) (p 2) = 0} =
      0 := by
  let E : Set (Fin 2 → α) := {q | (∀ i, q i ∈ U) ∧ K (q 0) (q 1) = 0}
  have hpair : ∀ k : Fin 3, (MeasureTheory.Measure.pi fun _ : Fin 3 ↦ μ)
      {p : Fin 3 → α | (fun j : Fin 2 ↦ p (k.succAbove j)) ∈ E} = 0 := by
    intro k
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ α) k
    have heq : {p : Fin 3 → α | (fun j : Fin 2 ↦ p (k.succAbove j)) ∈ E} =
        e ⁻¹' (Set.univ ×ˢ E) := by
      ext p; simp [e]; rfl
    rw [heq]
    refine (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ μ) k).preimage_null
      (s := Set.univ ×ˢ E) ?_
    rw [MeasureTheory.Measure.prod_prod, hE, mul_zero]
  have hsub : {p : Fin 3 → α | (∀ i, p i ∈ U) ∧
        2 * K (p 0) (p 1) * K (p 0) (p 2) * K (p 1) (p 2) = 0} ⊆
      {p : Fin 3 → α | (fun j : Fin 2 ↦ p ((2 : Fin 3).succAbove j)) ∈ E} ∪
      ({p : Fin 3 → α | (fun j : Fin 2 ↦ p ((1 : Fin 3).succAbove j)) ∈ E} ∪
       {p : Fin 3 → α | (fun j : Fin 2 ↦ p ((0 : Fin 3).succAbove j)) ∈ E}) := by
    rintro p ⟨hp, hprod⟩
    rcases mul_eq_zero.mp hprod with h012 | h12
    · rcases mul_eq_zero.mp h012 with h201 | h02
      · have h01 : K (p 0) (p 1) = 0 := (mul_eq_zero.mp h201).resolve_left (by norm_num)
        exact Or.inl ⟨fun j ↦ hp _, h01⟩
      · exact Or.inr (Or.inl ⟨fun j ↦ hp _, h02⟩)
    · exact Or.inr (Or.inr ⟨fun j ↦ hp _, h12⟩)
  exact measure_mono_null hsub
    (measure_union_null (hpair 2) (measure_union_null (hpair 1) (hpair 0)))

private lemma ae_mem_Ioo_fin_one (D : AnalyticBoundaryDomain) :
    ∀ᵐ t : Fin 1 → ℝ ∂(MeasureTheory.Measure.pi fun _ : Fin 1 ↦
      MeasureTheory.volume.restrict (Set.Ioo D.a D.b)),
      t 0 ∈ Set.Ioo D.a D.b := by
  rw [ae_iff]
  refine measure_pi_one_eq_zero (S := (Set.Ioo D.a D.b)ᶜ) ?_
  rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ioo]
  simp

private lemma ae_mem_Ioo_fin_two (D : AnalyticBoundaryDomain) :
    ∀ᵐ t : Fin 2 → ℝ ∂(MeasureTheory.Measure.pi fun _ : Fin 2 ↦
      MeasureTheory.volume.restrict (Set.Ioo D.a D.b)),
      ∀ h : Fin 2, t h ∈ Set.Ioo D.a D.b := by
  rw [ae_iff]
  have hcoord : ∀ s₀ s₁ : Set ℝ, (s₀ = (Set.Ioo D.a D.b)ᶜ ∨ s₁ = (Set.Ioo D.a D.b)ᶜ) →
      (MeasureTheory.Measure.pi fun _ : Fin 2 ↦
        MeasureTheory.volume.restrict (Set.Ioo D.a D.b)) (Set.univ.pi ![s₀, s₁]) = 0 := by
    rintro s₀ s₁ (rfl | rfl) <;>
      simp [MeasureTheory.Measure.pi_pi, Fin.prod_univ_two,
        MeasureTheory.Measure.restrict_apply' measurableSet_Ioo]
  have hsub : {t : Fin 2 → ℝ | ¬ ∀ h, t h ∈ Set.Ioo D.a D.b} ⊆
      Set.univ.pi ![((Set.Ioo D.a D.b)ᶜ), Set.univ] ∪
        Set.univ.pi ![Set.univ, ((Set.Ioo D.a D.b)ᶜ)] := by
    intro t ht
    simp only [Fin.forall_fin_two, not_and, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_univ_pi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_compl_iff, Set.mem_univ, and_true, true_and] at ht ⊢
    tauto
  exact measure_mono_null hsub
    (measure_union_null (hcoord _ _ (Or.inl rfl)) (hcoord _ _ (Or.inr rfl)))

private def equivFinTwoSumOneOne : Fin 2 ≃ Fin 1 ⊕ Fin 1 where
  toFun := Fin.cases (Sum.inl 0) fun _ ↦ Sum.inr 0
  invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  left_inv := by decide
  right_inv := by decide

private def equivFinThreeSumTwoOne : Fin 3 ≃ Fin 2 ⊕ Fin 1 where
  toFun := Fin.cases (Sum.inl 0) (Fin.cases (Sum.inl 1) fun _ ↦ Sum.inr 0)
  invFun := Sum.elim (Fin.castAdd 1) (fun _ ↦ 2)
  left_inv := by decide
  right_inv := by decide

private def equivFinThreeSumOneTwo : Fin 3 ≃ Fin 1 ⊕ Fin 2 where
  toFun := Fin.cases (Sum.inl 0) (Fin.cases (Sum.inr 0) fun _ ↦ Sum.inr 1)
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv := by decide
  right_inv := by decide

private lemma det_kansaMatrix_two_zero (ν : ℕ)
    (P : Fin 2 → EuclideanSpace ℝ (Fin 2)) (Q : Fin 0 → EuclideanSpace ℝ (Fin 2)) :
    (kansaMatrix ν P Q).det = -(tpsLaplacianKernel ν (P 0) (P 1)) ^ 2 := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sumEmpty (Fin 2) (Fin 0)).symm, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Equiv.sumEmpty_symm_apply, kansaMatrix_inl_inl,
    tpsLaplacianKernel_self]
  rw [tpsLaplacianKernel_symm ν (P 1) (P 0)]
  ring

private lemma det_kansaMatrix_one_one {ν : ℕ} (hν : 1 ≤ ν)
    (P : Fin 1 → EuclideanSpace ℝ (Fin 2)) (Q : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    (kansaMatrix ν P Q).det =
      -(tpsKernel ν (P 0) (Q 0) * tpsLaplacianKernel ν (P 0) (Q 0)) := by
  rw [← Matrix.det_submatrix_equiv_self equivFinTwoSumOneOne, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply]
  change tpsLaplacianKernel ν (P 0) (P 0) * tpsKernel ν (Q 0) (Q 0) -
    tpsLaplacianKernel ν (P 0) (Q 0) * tpsKernel ν (Q 0) (P 0) = _
  rw [tpsLaplacianKernel_self, tpsKernel_self hν, tpsKernel_symm ν (Q 0) (P 0)]
  ring

private lemma det_kansaMatrix_zero_two {ν : ℕ} (hν : 1 ≤ ν)
    (P : Fin 0 → EuclideanSpace ℝ (Fin 2)) (Q : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (kansaMatrix ν P Q).det = -(tpsKernel ν (Q 0) (Q 1)) ^ 2 := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.emptySum (Fin 0) (Fin 2)).symm, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Equiv.emptySum_symm_apply, kansaMatrix_inr_inr,
    tpsKernel_self hν]
  rw [tpsKernel_symm ν (Q 1) (Q 0)]
  ring

private lemma det_kansaMatrix_three_zero (ν : ℕ)
    (P : Fin 3 → EuclideanSpace ℝ (Fin 2)) (Q : Fin 0 → EuclideanSpace ℝ (Fin 2)) :
    (kansaMatrix ν P Q).det =
      2 * tpsLaplacianKernel ν (P 0) (P 1) * tpsLaplacianKernel ν (P 0) (P 2) *
        tpsLaplacianKernel ν (P 1) (P 2) := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sumEmpty (Fin 3) (Fin 0)).symm,
    Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Equiv.sumEmpty_symm_apply, kansaMatrix_inl_inl,
    tpsLaplacianKernel_self]
  rw [tpsLaplacianKernel_symm ν (P 1) (P 0), tpsLaplacianKernel_symm ν (P 2) (P 0),
    tpsLaplacianKernel_symm ν (P 2) (P 1)]
  ring

private lemma det_kansaMatrix_zero_three {ν : ℕ} (hν : 1 ≤ ν)
    (P : Fin 0 → EuclideanSpace ℝ (Fin 2)) (Q : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (kansaMatrix ν P Q).det =
      2 * tpsKernel ν (Q 0) (Q 1) * tpsKernel ν (Q 0) (Q 2) *
        tpsKernel ν (Q 1) (Q 2) := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.emptySum (Fin 0) (Fin 3)).symm,
    Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Equiv.emptySum_symm_apply, kansaMatrix_inr_inr,
    tpsKernel_self hν]
  rw [tpsKernel_symm ν (Q 1) (Q 0), tpsKernel_symm ν (Q 2) (Q 0), tpsKernel_symm ν (Q 2) (Q 1)]
  ring

private lemma det_kansaMatrix_two_one {ν : ℕ} (hν : 1 ≤ ν)
    (P : Fin 2 → EuclideanSpace ℝ (Fin 2)) (Q : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    (kansaMatrix ν P Q).det =
      tpsLaplacianKernel ν (P 0) (P 1) *
        (tpsKernel ν (P 0) (Q 0) * tpsLaplacianKernel ν (P 1) (Q 0) +
          tpsKernel ν (P 1) (Q 0) * tpsLaplacianKernel ν (P 0) (Q 0)) := by
  rw [← Matrix.det_submatrix_equiv_self equivFinThreeSumTwoOne, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]
  let L := tpsLaplacianKernel ν
  let K := tpsKernel ν
  change L (P 0) (P 0) * L (P 1) (P 1) * K (Q 0) (Q 0) -
    L (P 0) (P 0) * L (P 1) (Q 0) * K (Q 0) (P 1) -
    L (P 0) (P 1) * L (P 1) (P 0) * K (Q 0) (Q 0) +
    L (P 0) (P 1) * L (P 1) (Q 0) * K (Q 0) (P 0) +
    L (P 0) (Q 0) * L (P 1) (P 0) * K (Q 0) (P 1) -
    L (P 0) (Q 0) * L (P 1) (P 1) * K (Q 0) (P 0) = _
  dsimp only [L, K]
  rw [tpsLaplacianKernel_self, tpsLaplacianKernel_self, tpsKernel_self hν,
    tpsLaplacianKernel_symm ν (P 1) (P 0), tpsKernel_symm ν (Q 0) (P 0),
    tpsKernel_symm ν (Q 0) (P 1)]
  ring

private lemma det_kansaMatrix_one_two {ν : ℕ} (hν : 1 ≤ ν)
    (P : Fin 1 → EuclideanSpace ℝ (Fin 2)) (Q : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (kansaMatrix ν P Q).det =
      tpsKernel ν (Q 0) (Q 1) *
        (tpsKernel ν (P 0) (Q 0) * tpsLaplacianKernel ν (P 0) (Q 1) +
          tpsKernel ν (P 0) (Q 1) * tpsLaplacianKernel ν (P 0) (Q 0)) := by
  rw [← Matrix.det_submatrix_equiv_self equivFinThreeSumOneTwo, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]
  let L := tpsLaplacianKernel ν
  let K := tpsKernel ν
  change L (P 0) (P 0) * K (Q 0) (Q 0) * K (Q 1) (Q 1) -
    L (P 0) (P 0) * K (Q 0) (Q 1) * K (Q 1) (Q 0) -
    L (P 0) (Q 0) * K (Q 0) (P 0) * K (Q 1) (Q 1) +
    L (P 0) (Q 0) * K (Q 0) (Q 1) * K (Q 1) (P 0) +
    L (P 0) (Q 1) * K (Q 0) (P 0) * K (Q 1) (Q 0) -
    L (P 0) (Q 1) * K (Q 0) (Q 0) * K (Q 1) (P 0) = _
  dsimp only [L, K]
  rw [tpsLaplacianKernel_self, tpsKernel_self hν, tpsKernel_self hν,
    tpsKernel_symm ν (Q 0) (P 0), tpsKernel_symm ν (Q 1) (P 0), tpsKernel_symm ν (Q 1) (Q 0)]
  ring

/-! ### 4. All Three $N = 2$ Base Cases -/

private lemma measure_pi_two_zero_eq_zero (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) :
    (MeasureTheory.Measure.pi fun _ : Fin 2 ↦ MeasureTheory.volume.restrict D.Ω)
      {P : Fin 2 → EuclideanSpace ℝ (Fin 2) |
        (∀ i, P i ∈ D.Ω) ∧ tpsLaplacianKernel ν (P 0) (P 1) = 0} = 0 := by
  have hp0 : Measurable (fun P : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ P 0) := measurable_pi_apply 0
  have hp1 : Measurable (fun P : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ P 1) := measurable_pi_apply 1
  have hmeas : MeasurableSet {P : Fin 2 → EuclideanSpace ℝ (Fin 2) |
      P 0 ∈ D.Ω ∧ P 1 ∈ D.Ω ∧ tpsLaplacianKernel ν (P 0) (P 1) = 0} :=
    (D.isOpen_Ω.measurableSet.preimage hp0).inter
      ((D.isOpen_Ω.measurableSet.preimage hp1).inter
        ((measurableSet_singleton (0 : ℝ)).preimage
          ((measurable_tpsLaplacianKernel ν).comp (hp0.prodMk hp1))))
  have heq : {P : Fin 2 → EuclideanSpace ℝ (Fin 2) |
      (∀ i, P i ∈ D.Ω) ∧ tpsLaplacianKernel ν (P 0) (P 1) = 0} =
      {P : Fin 2 → EuclideanSpace ℝ (Fin 2) |
        P 0 ∈ D.Ω ∧ P 1 ∈ D.Ω ∧ tpsLaplacianKernel ν (P 0) (P 1) = 0} := by
    ext P; simp [Fin.forall_fin_two, and_assoc]
  rw [heq]
  refine measure_pi_two_eq_zero
    (fun P₀ P₁ ↦ P₀ ∈ D.Ω ∧ P₁ ∈ D.Ω ∧ tpsLaplacianKernel ν P₀ P₁ = 0) hmeas ?_
  filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with P₀ hP₀
  refine restrict_Ω_measure_eq_zero D ?_
  have hsub : {P₁ ∈ D.Ω | P₀ ∈ D.Ω ∧ P₁ ∈ D.Ω ∧ tpsLaplacianKernel ν P₀ P₁ = 0} ⊆
      {P₁ ∈ D.Ω | tpsLaplacianKernel ν P₁ P₀ = 0} :=
    fun P₁ ⟨hP₁, _, _, hlap⟩ ↦ ⟨hP₁, tpsLaplacianKernel_symm ν P₀ P₁ ▸ hlap⟩
  refine measure_mono_null hsub ?_
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp D.isOpen_Ω P₀ hP₀
  let s : ℝ := min (r / 2) (Real.exp (-2 / (ν : ℝ)) / 2)
  have hs_pos : 0 < s := lt_min (half_pos hr) (half_pos (Real.exp_pos _))
  let P₁ : EuclideanSpace ℝ (Fin 2) := P₀ + s • unitVec0
  have hP₁_Ω : P₁ ∈ D.Ω := hrΩ (by
    rw [Metric.mem_ball, dist_eq_norm, norm_add_smul_unitVec0_sub P₀ hs_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))
  have hP₁_val : tpsLaplacianKernel ν P₁ P₀ ≠ 0 := by
    rw [tpsLaplacianKernel_add_smul_unitVec0 ν P₀ hs_pos]
    have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
    have hlog : Real.log s < -2 / (ν : ℝ) :=
      (Real.log_lt_iff_lt_exp hs_pos).mpr
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self (Real.exp_pos _)))
    have hlin : (ν : ℝ) * Real.log s + 1 < 0 := by
      have hmul := mul_lt_mul_of_pos_left hlog hν_pos
      have hcancel : (ν : ℝ) * (-2 / (ν : ℝ)) = -2 := by field_simp [hν_pos.ne']
      linarith
    exact mul_ne_zero (mul_ne_zero (by positivity) (pow_pos hs_pos _).ne') hlin.ne
  exact ((analyticOnNhd_tpsLaplacianKernel hν P₀).mono
      (fun x (hx : x ∈ D.Ω \ {P₀}) ↦ hx.2)).measure_setOf_eq_zero_sdiff_finite
    (by simp : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
    D.isOpen_Ω D.isConnected_Ω (Set.finite_singleton P₀)
    ⟨P₁, ⟨hP₁_Ω, add_smul_unitVec0_ne P₀ hs_pos⟩, hP₁_val⟩

/-- Almost-sure nonsingularity of the $(2, 0)$ TPS-Kansa collocation matrix (two interior points,
zero boundary points). -/
theorem volume_singularConfigSet_two_zero (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) :
    domainConfigMeasure D 2 0 (singularConfigSet D ν 2 0) = 0 := by
  have hsub : singularConfigSet D ν 2 0 ⊆
      {P : Fin 2 → EuclideanSpace ℝ (Fin 2) |
        (∀ i, P i ∈ D.Ω) ∧ tpsLaplacianKernel ν (P 0) (P 1) = 0} ×ˢ Set.univ := by
    rintro ⟨P, t⟩ ⟨hP, _, hdet⟩
    rw [det_kansaMatrix_two_zero, neg_eq_zero, sq_eq_zero_iff] at hdet
    exact ⟨⟨hP, hdet⟩, trivial⟩
  refine measure_mono_null hsub ?_
  rw [domainConfigMeasure_def, MeasureTheory.Measure.prod_prod,
    measure_pi_two_zero_eq_zero D hν, zero_mul]

/-- Almost-sure nonsingularity of the $(1, 1)$ TPS-Kansa collocation matrix (one interior point,
one boundary point). -/
theorem volume_singularConfigSet_one_one (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) :
    domainConfigMeasure D 1 1 (singularConfigSet D ν 1 1) = 0 := by
  refine prod_null_of_ae_snd_slice_null (measurableSet_singularConfigSet D ν 1 1) ?_
  filter_upwards [ae_mem_Ioo_fin_one D] with t ht0
  have hsub : {P : Fin 1 → EuclideanSpace ℝ (Fin 2) | (P, t) ∈ singularConfigSet D ν 1 1} ⊆
      {P : Fin 1 → EuclideanSpace ℝ (Fin 2) |
        P 0 ∈ {x ∈ D.Ω |
          tpsKernel ν x (D.γ (t 0)) * tpsLaplacianKernel ν x (D.γ (t 0)) = 0}} := by
    rintro P ⟨hP, _, hdet⟩
    rw [det_kansaMatrix_one_one hν, neg_eq_zero] at hdet
    exact ⟨hP 0, hdet⟩
  refine measure_mono_null hsub (measure_pi_one_eq_zero (restrict_Ω_measure_eq_zero D ?_))
  have hsub' : {x ∈ D.Ω | x ∈ D.Ω ∧
        tpsKernel ν x (D.γ (t 0)) * tpsLaplacianKernel ν x (D.γ (t 0)) = 0} ⊆
      {x ∈ D.Ω | tpsKernel ν x (D.γ (t 0)) * tpsLaplacianKernel ν x (D.γ (t 0)) = 0} :=
    fun x ⟨hx, _, hmul⟩ ↦ ⟨hx, hmul⟩
  refine measure_mono_null hsub' ?_
  let Q : EuclideanSpace ℝ (Fin 2) := D.γ (t 0)
  have hdisj : ∀ P ∈ D.Ω, P ∉ ({Q} : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun P hP hPQ ↦ D.ne_of_mem_Ω_of_mem_Icc hP (Set.Ioo_subset_Icc_self ht0)
      (Set.mem_singleton_iff.mp hPQ)
  have hF_an : AnalyticOnNhd ℝ (fun P ↦ tpsKernel ν P Q * tpsLaplacianKernel ν P Q)
      (Set.univ \ {Q}) :=
    ((analyticOnNhd_tpsKernel hν Q).mono (fun x (hx : x ∈ Set.univ \ {Q}) ↦ hx.2)).mul
      ((analyticOnNhd_tpsLaplacianKernel hν Q).mono (fun x (hx : x ∈ Set.univ \ {Q}) ↦ hx.2))
  let r₀ : ℝ := Real.exp (-2 / (ν : ℝ))
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_lt_one : r₀ < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
  let P₀ : EuclideanSpace ℝ (Fin 2) := Q + r₀ • unitVec0
  have hP₀_ne : tpsKernel ν P₀ Q * tpsLaplacianKernel ν P₀ Q ≠ 0 := by
    rw [tpsKernel_add_smul_unitVec0 ν Q hr₀_pos, tpsLaplacianKernel_add_smul_unitVec0 ν Q hr₀_pos]
    have hlog_ne : Real.log r₀ ≠ 0 := (Real.log_neg hr₀_pos hr₀_lt_one).ne
    have hν_ne : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlin_eq : (ν : ℝ) * Real.log r₀ + 1 = -1 := by
      rw [Real.log_exp]; field_simp [hν_ne]; norm_num
    rw [hlin_eq]
    positivity
  exact measure_Ω_eq_zero_of_analyticOnNhd_univ_sdiff D (Set.finite_singleton Q) hdisj
    hF_an ⟨P₀, ⟨trivial, add_smul_unitVec0_ne Q hr₀_pos⟩, hP₀_ne⟩

private lemma exists_mem_component_tpsKernel_ne_zero
    (D : AnalyticBoundaryDomain) (ν : ℕ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo D.a D.b)
    (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Ioo D.a D.b \ {t ∈ Set.Ioo D.a D.b | D.γ t ∈ ({D.γ t₀} : Set _)}) :
    ∃ s₁ ∈ connectedComponentIn
        (Set.Ioo D.a D.b \ {t ∈ Set.Ioo D.a D.b | D.γ t ∈ ({D.γ t₀} : Set _)}) s₀,
      tpsKernel ν (D.γ s₁) (D.γ t₀) ≠ 0 := by
  let Q : EuclideanSpace ℝ (Fin 2) := D.γ t₀
  let St : Set ℝ := {t ∈ Set.Ioo D.a D.b | D.γ t ∈ ({Q} : Set _)}
  let W : Set ℝ := Set.Ioo D.a D.b \ St
  let C : Set ℝ := connectedComponentIn W s₀
  have hSt_fin : St.Finite :=
    (D.analyticOnNhd_γ.finite_preimage_of_deriv_ne_zero D.a_lt_b D.regular_γ Q).subset
      fun t ht ↦ ⟨Set.Ioo_subset_Icc_self ht.1, ht.2⟩
  have hW_open : IsOpen W := isOpen_Ioo.sdiff hSt_fin.isClosed
  have hC_open : IsOpen C := hW_open.connectedComponentIn
  have hC_sub : C ⊆ W := connectedComponentIn_subset W s₀
  have hs₀_C : s₀ ∈ C := mem_connectedComponentIn hs₀
  have hC_ne : C.Nonempty := ⟨s₀, hs₀_C⟩
  have hC_bddBelow : BddBelow C := ⟨D.a, fun x hx ↦ (hC_sub hx).1.1.le⟩
  have hC_bddAbove : BddAbove C := ⟨D.b, fun x hx ↦ (hC_sub hx).1.2.le⟩
  let u : ℝ := sInf C
  let v : ℝ := sSup C
  have hau : D.a ≤ u := le_csInf hC_ne fun x hx ↦ (hC_sub hx).1.1.le
  have hvb : v ≤ D.b := csSup_le hC_ne fun x hx ↦ (hC_sub hx).1.2.le
  have hus₀ : u < s₀ := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_open s₀ hs₀_C
    have hmem : s₀ - δ / 2 ∈ C := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    linarith [csInf_le hC_bddBelow hmem]
  have hs₀v : s₀ < v := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_open s₀ hs₀_C
    have hmem : s₀ + δ / 2 ∈ C := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    linarith [le_csSup hC_bddAbove hmem]
  have hIoo_C : Set.Ioo u v ⊆ C := by
    intro z hz
    obtain ⟨x, hxC, hxz⟩ := exists_lt_of_csInf_lt hC_ne hz.1
    obtain ⟨y, hyC, hzy⟩ := exists_lt_of_lt_csSup hC_ne hz.2
    exact isPreconnected_connectedComponentIn.ordConnected.out hxC hyC ⟨hxz.le, hzy.le⟩
  have hu_nW : u ∉ W := by
    intro huW
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open u huW
    obtain ⟨x, hxC, hxu⟩ := exists_lt_of_csInf_lt hC_ne (lt_add_of_pos_right u (half_pos hδ))
    have hx_ball : x ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hC_bddBelow hxC))]
      linarith
    have hCeq : C = connectedComponentIn W x := connectedComponentIn_eq hxC
    have hsub_C : Metric.ball u δ ⊆ C := by
      rw [hCeq]
      exact (convex_ball u δ).isPreconnected.subset_connectedComponentIn hx_ball hball
    have hmem : u - δ / 2 ∈ C := hsub_C (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    linarith [csInf_le hC_bddBelow hmem]
  have hv_nW : v ∉ W := by
    intro hvW
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open v hvW
    obtain ⟨y, hyC, hvy⟩ := exists_lt_of_lt_csSup hC_ne (sub_lt_self v (half_pos hδ))
    have hy_ball : y ∈ Metric.ball v δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (le_csSup hC_bddAbove hyC))]
      linarith
    have hCeq : C = connectedComponentIn W y := connectedComponentIn_eq hyC
    have hsub_C : Metric.ball v δ ⊆ C := by
      rw [hCeq]
      exact (convex_ball v δ).isPreconnected.subset_connectedComponentIn hy_ball hball
    have hmem : v + δ / 2 ∈ C := hsub_C (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    linarith [le_csSup hC_bddAbove hmem]
  have hend : (u ∈ Set.Ioo D.a D.b ∧ D.γ u = Q) ∨ (v ∈ Set.Ioo D.a D.b ∧ D.γ v = Q) := by
    by_cases hu_Ioo : u ∈ Set.Ioo D.a D.b
    · exact Or.inl ⟨hu_Ioo, by_contra fun hneQ ↦ hu_nW ⟨hu_Ioo, fun hmem ↦ hneQ hmem.2⟩⟩
    · have hu_eq : u = D.a := (eq_or_lt_of_le hau).resolve_right
        (fun hau' ↦ hu_Ioo ⟨hau', lt_trans hus₀ (hC_sub hs₀_C).1.2⟩) |>.symm
      by_cases hv_Ioo : v ∈ Set.Ioo D.a D.b
      · exact Or.inr ⟨hv_Ioo, by_contra fun hneQ ↦ hv_nW ⟨hv_Ioo, fun hmem ↦ hneQ hmem.2⟩⟩
      · have hv_eq : v = D.b := (eq_or_lt_of_le hvb).resolve_right
          (fun hvb' ↦ hv_Ioo ⟨lt_trans (hC_sub hs₀_C).1.1 hs₀v, hvb'⟩)
        exact False.elim ((hC_sub (hIoo_C ⟨hu_eq ▸ ht₀.1, hv_eq ▸ ht₀.2⟩)).2 ⟨ht₀, rfl⟩)
  have hpick : ∃ s₁ ∈ Set.Ioo u v, ‖D.γ s₁ - Q‖ < 1 := by
    have hball_of_eq : ∀ {w : ℝ}, w ∈ Set.Ioo D.a D.b → D.γ w = Q →
        ∃ δ > 0, Metric.ball w δ ⊆ (fun t ↦ ‖D.γ t - Q‖) ⁻¹' Set.Iio 1 := by
      intro w hw hwQ
      have hcont : ContinuousAt (fun t ↦ ‖D.γ t - Q‖) w :=
        ((D.analyticOnNhd_γ w (Set.Ioo_subset_Icc_self hw)).continuousAt.sub
          continuousAt_const).norm
      exact Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds
        (Iio_mem_nhds (by rw [hwQ, sub_self, norm_zero]; norm_num)))
    rcases hend with ⟨hu_Ioo, huQ⟩ | ⟨hv_Ioo, hvQ⟩
    · obtain ⟨δ, hδ, hball⟩ := hball_of_eq hu_Ioo huQ
      let s₁ : ℝ := min (u + δ / 2) ((u + v) / 2)
      refine ⟨s₁, ⟨lt_min (lt_add_of_pos_right u (half_pos hδ)) (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr
        (lt_min (lt_add_of_pos_right u (half_pos hδ)) (by linarith)))]
      linarith [min_le_left (u + δ / 2) ((u + v) / 2)]
    · obtain ⟨δ, hδ, hball⟩ := hball_of_eq hv_Ioo hvQ
      let s₁ : ℝ := max (v - δ / 2) ((u + v) / 2)
      refine ⟨s₁, ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
        max_lt (sub_lt_self v (half_pos hδ)) (by linarith)⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr
        (max_lt (sub_lt_self v (half_pos hδ)) (by linarith)))]
      linarith [le_max_left (v - δ / 2) ((u + v) / 2)]
  obtain ⟨s₁, hs₁_Ioo, hs₁_lt⟩ := hpick
  have hs₁_C : s₁ ∈ C := hIoo_C hs₁_Ioo
  refine ⟨s₁, hs₁_C, ?_⟩
  rw [tpsKernel_apply]
  have hs₁_ne : D.γ s₁ ≠ Q := fun h ↦ (hC_sub hs₁_C).2 ⟨(hC_sub hs₁_C).1, h⟩
  have hnorm_pos : 0 < ‖D.γ s₁ - Q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs₁_ne)
  exact mul_ne_zero (pow_pos hnorm_pos _).ne' (Real.log_neg hnorm_pos hs₁_lt).ne

private lemma measurableSet_Ioo_fin_two_and (D : AnalyticBoundaryDomain)
    {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) :
    MeasurableSet {t : Fin 2 → ℝ | t 0 ∈ Set.Ioo D.a D.b ∧ t 1 ∈ Set.Ioo D.a D.b ∧ t ∈ S} :=
  (measurableSet_Ioo.preimage (measurable_pi_apply 0)).inter
    ((measurableSet_Ioo.preimage (measurable_pi_apply 1)).inter hS)

private lemma measure_pi_zero_two_eq_zero (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) :
    (MeasureTheory.Measure.pi fun _ : Fin 2 ↦ MeasureTheory.volume.restrict (Set.Ioo D.a D.b))
      {t : Fin 2 → ℝ | (∀ h, t h ∈ Set.Ioo D.a D.b) ∧
        tpsKernel ν (D.γ (t 0)) (D.γ (t 1)) = 0} = 0 := by
  let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := Set.piecewise (Set.Icc D.a D.b) D.γ 0
  have hγ₀_meas : Measurable γ₀ :=
    D.analyticOnNhd_γ.continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
  have ht0 : Measurable (fun t : Fin 2 → ℝ ↦ γ₀ (t 0)) := hγ₀_meas.comp (measurable_pi_apply 0)
  have ht1 : Measurable (fun t : Fin 2 → ℝ ↦ γ₀ (t 1)) := hγ₀_meas.comp (measurable_pi_apply 1)
  have hmeas := measurableSet_Ioo_fin_two_and D
    ((measurableSet_singleton (0 : ℝ)).preimage (measurable_tpsKernel_comp ν ht0 ht1))
  have heq : {t : Fin 2 → ℝ | (∀ h, t h ∈ Set.Ioo D.a D.b) ∧
        tpsKernel ν (D.γ (t 0)) (D.γ (t 1)) = 0} =
      {t : Fin 2 → ℝ | t 0 ∈ Set.Ioo D.a D.b ∧ t 1 ∈ Set.Ioo D.a D.b ∧
        tpsKernel ν (γ₀ (t 0)) (γ₀ (t 1)) = 0} := by
    ext t
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, and_assoc]
    refine and_congr_right fun ht0' ↦ and_congr_right fun ht1' ↦ ?_
    dsimp only [γ₀]
    rw [Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self ht0'),
      Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self ht1')]
  rw [heq]
  refine measure_pi_two_eq_zero
    (fun t₀ t₁ ↦ t₀ ∈ Set.Ioo D.a D.b ∧ t₁ ∈ Set.Ioo D.a D.b ∧
      tpsKernel ν (γ₀ t₀) (γ₀ t₁) = 0) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t₀ ht₀
  refine restrict_Ioo_measure_eq_zero D ?_
  have hsub : {t₁ ∈ Set.Ioo D.a D.b | t₀ ∈ Set.Ioo D.a D.b ∧ t₁ ∈ Set.Ioo D.a D.b ∧
        tpsKernel ν (γ₀ t₀) (γ₀ t₁) = 0} ⊆
      {t₁ ∈ Set.Ioo D.a D.b | tpsKernel ν (D.γ t₁) (D.γ t₀) = 0} := by
    rintro t₁ ⟨ht₁, _, _, htps⟩
    dsimp only [γ₀] at htps
    rw [Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self ht₀),
      Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self ht₁),
      tpsKernel_symm] at htps
    exact ⟨ht₁, htps⟩
  refine measure_mono_null hsub ?_
  have hF_an : AnalyticOnNhd ℝ (fun P ↦ tpsKernel ν P (D.γ t₀)) (Set.univ \ {D.γ t₀}) :=
    (analyticOnNhd_tpsKernel hν (D.γ t₀)).mono fun _ h ↦ h.2
  exact AnalyticOnNhd.volume_Ioo_preimage_eq_zero_of_component_ne_zero
    D.a_lt_b D.analyticOnNhd_γ D.regular_γ (Set.finite_singleton (D.γ t₀)) hF_an
    (exists_mem_component_tpsKernel_ne_zero D ν ht₀)

/-- Almost-sure nonsingularity of the $(0, 2)$ TPS-Kansa collocation matrix (zero interior points,
two boundary points). -/
theorem volume_singularConfigSet_zero_two (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) :
    domainConfigMeasure D 0 2 (singularConfigSet D ν 0 2) = 0 := by
  have hsub : singularConfigSet D ν 0 2 ⊆
      Set.univ ×ˢ {t : Fin 2 → ℝ | (∀ h, t h ∈ Set.Ioo D.a D.b) ∧
        tpsKernel ν (D.γ (t 0)) (D.γ (t 1)) = 0} := by
    rintro ⟨P, t⟩ ⟨_, ht, hdet⟩
    rw [det_kansaMatrix_zero_two hν, neg_eq_zero, sq_eq_zero_iff] at hdet
    exact ⟨trivial, ht, hdet⟩
  refine measure_mono_null hsub ?_
  rw [domainConfigMeasure_def, MeasureTheory.Measure.prod_prod,
    measure_pi_zero_two_eq_zero D hν, mul_zero]

/-! ### 5. All Four $N = 3$ Base Cases -/

/-- Almost-sure nonsingularity of the $(3, 0)$ TPS-Kansa collocation matrix (three interior points,
zero boundary points). -/
theorem volume_singularConfigSet_three_zero (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) :
    domainConfigMeasure D 3 0 (singularConfigSet D ν 3 0) = 0 := by
  have hpi3 := measure_pi_three_symm_kernel_eq_zero D.Ω (tpsLaplacianKernel ν)
    (measure_pi_two_zero_eq_zero D hν)
  have hsub : singularConfigSet D ν 3 0 ⊆
      {P : Fin 3 → EuclideanSpace ℝ (Fin 2) | (∀ i, P i ∈ D.Ω) ∧
        2 * tpsLaplacianKernel ν (P 0) (P 1) * tpsLaplacianKernel ν (P 0) (P 2) *
          tpsLaplacianKernel ν (P 1) (P 2) = 0} ×ˢ Set.univ := by
    rintro ⟨P, t⟩ ⟨hP, _, hdet⟩
    rw [det_kansaMatrix_three_zero] at hdet
    exact ⟨⟨hP, hdet⟩, trivial⟩
  refine measure_mono_null hsub ?_
  rw [domainConfigMeasure_def, MeasureTheory.Measure.prod_prod, hpi3, zero_mul]

/-- Almost-sure nonsingularity of the $(0, 3)$ TPS-Kansa collocation matrix (zero interior points,
three boundary points). -/
theorem volume_singularConfigSet_zero_three (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) :
    domainConfigMeasure D 0 3 (singularConfigSet D ν 0 3) = 0 := by
  have hpi3 := measure_pi_three_symm_kernel_eq_zero
    (Set.Ioo D.a D.b) (fun t₀ t₁ ↦ tpsKernel ν (D.γ t₀) (D.γ t₁))
    (measure_pi_zero_two_eq_zero D hν)
  have hsub : singularConfigSet D ν 0 3 ⊆
      Set.univ ×ˢ {t : Fin 3 → ℝ | (∀ h, t h ∈ Set.Ioo D.a D.b) ∧
        2 * tpsKernel ν (D.γ (t 0)) (D.γ (t 1)) * tpsKernel ν (D.γ (t 0)) (D.γ (t 2)) *
          tpsKernel ν (D.γ (t 1)) (D.γ (t 2)) = 0} := by
    rintro ⟨P, t⟩ ⟨_, ht, hdet⟩
    rw [det_kansaMatrix_zero_three hν] at hdet
    exact ⟨trivial, ht, hdet⟩
  refine measure_mono_null hsub ?_
  rw [domainConfigMeasure_def, MeasureTheory.Measure.prod_prod, hpi3, mul_zero]

private lemma ae_tpsKernel_ne_zero_on_Ω (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo D.a D.b) :
    ∀ᵐ P₀ ∂(MeasureTheory.volume.restrict D.Ω), tpsKernel ν P₀ (D.γ t₀) ≠ 0 := by
  rw [ae_iff]
  refine restrict_Ω_measure_eq_zero D ?_
  let Q : EuclideanSpace ℝ (Fin 2) := D.γ t₀
  have hdisj : ∀ P ∈ D.Ω, P ∉ ({Q} : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun P hP hPQ ↦ D.ne_of_mem_Ω_of_mem_Icc hP (Set.Ioo_subset_Icc_self ht₀)
      (Set.mem_singleton_iff.mp hPQ)
  have hF_an : AnalyticOnNhd ℝ (fun P ↦ tpsKernel ν P Q) (Set.univ \ {Q}) :=
    (analyticOnNhd_tpsKernel hν Q).mono fun _ h ↦ h.2
  let P₀ : EuclideanSpace ℝ (Fin 2) := Q + (1 / 2 : ℝ) • unitVec0
  have hP₀_ne : tpsKernel ν P₀ Q ≠ 0 := by
    rw [tpsKernel_add_smul_unitVec0 ν Q (by norm_num)]
    have hlog : Real.log (1 / 2 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
    positivity
  simpa only [not_not] using measure_Ω_eq_zero_of_analyticOnNhd_univ_sdiff D
    (Set.finite_singleton Q) hdisj hF_an
    ⟨P₀, ⟨trivial, add_smul_unitVec0_ne Q (by norm_num)⟩, hP₀_ne⟩

/-- Almost-sure nonsingularity of the $(2, 1)$ TPS-Kansa collocation matrix (two interior points,
one boundary point). -/
theorem volume_singularConfigSet_two_one (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) :
    domainConfigMeasure D 2 1 (singularConfigSet D ν 2 1) = 0 := by
  let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := Set.piecewise (Set.Icc D.a D.b) D.γ 0
  have hγ₀_meas : Measurable γ₀ :=
    D.analyticOnNhd_γ.continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
  let S₁ : Set ((Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 1 → ℝ)) :=
    {P : Fin 2 → EuclideanSpace ℝ (Fin 2) |
      (∀ i, P i ∈ D.Ω) ∧ tpsLaplacianKernel ν (P 0) (P 1) = 0} ×ˢ Set.univ
  have hS₁_null : domainConfigMeasure D 2 1 S₁ = 0 := by
    rw [domainConfigMeasure_def, MeasureTheory.Measure.prod_prod,
      measure_pi_two_zero_eq_zero D hν, zero_mul]
  let cross : (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 1 → ℝ) → ℝ := fun pt ↦
    tpsKernel ν (pt.1 0) (γ₀ (pt.2 0)) * tpsLaplacianKernel ν (pt.1 1) (γ₀ (pt.2 0)) +
      tpsKernel ν (pt.1 1) (γ₀ (pt.2 0)) * tpsLaplacianKernel ν (pt.1 0) (γ₀ (pt.2 0))
  let S₂ : Set ((Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 1 → ℝ)) :=
    {pt | (∀ i, pt.1 i ∈ D.Ω) ∧ (∀ h, pt.2 h ∈ Set.Ioo D.a D.b) ∧ cross pt = 0}
  have hS₂_meas : MeasurableSet S₂ :=
    measurableSet_config_cross D ν 2 1
      ((measurable_pi_apply 0).comp measurable_fst) ((measurable_pi_apply 1).comp measurable_fst)
      (hγ₀_meas.comp ((measurable_pi_apply 0).comp measurable_snd))
      (hγ₀_meas.comp ((measurable_pi_apply 0).comp measurable_snd))
  have hS₂_null : domainConfigMeasure D 2 1 S₂ = 0 := by
    rw [domainConfigMeasure_def]
    refine prod_null_of_ae_snd_slice_null hS₂_meas ?_
    filter_upwards [ae_mem_Ioo_fin_one D] with t ht0
    let Q : EuclideanSpace ℝ (Fin 2) := D.γ (t 0)
    have hslice_meas : MeasurableSet {P : Fin 2 → EuclideanSpace ℝ (Fin 2) | (P, t) ∈ S₂} :=
      hS₂_meas.preimage measurable_prodMk_right
    have heq_slice : {P : Fin 2 → EuclideanSpace ℝ (Fin 2) | (P, t) ∈ S₂} =
        {P : Fin 2 → EuclideanSpace ℝ (Fin 2) | P 0 ∈ D.Ω ∧ P 1 ∈ D.Ω ∧
          (tpsKernel ν (P 0) Q * tpsLaplacianKernel ν (P 1) Q +
            tpsKernel ν (P 1) Q * tpsLaplacianKernel ν (P 0) Q = 0)} := by
      ext P
      simp only [S₂, cross, Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.forall_fin_one, ht0,
        true_and, and_assoc]
      dsimp only [γ₀]
      rw [Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self ht0)]
    rw [heq_slice]
    refine measure_pi_two_eq_zero
      (fun P₀ P₁ ↦ P₀ ∈ D.Ω ∧ P₁ ∈ D.Ω ∧
        (tpsKernel ν P₀ Q * tpsLaplacianKernel ν P₁ Q +
          tpsKernel ν P₁ Q * tpsLaplacianKernel ν P₀ Q = 0))
      (heq_slice ▸ hslice_meas) ?_
    filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet,
      ae_tpsKernel_ne_zero_on_Ω D hν ht0] with P₀ hP₀ hP₀_ne
    refine restrict_Ω_measure_eq_zero D ?_
    have hsub1 : {P₁ ∈ D.Ω | P₀ ∈ D.Ω ∧ P₁ ∈ D.Ω ∧
          (tpsKernel ν P₀ Q * tpsLaplacianKernel ν P₁ Q +
            tpsKernel ν P₁ Q * tpsLaplacianKernel ν P₀ Q = 0)} ⊆
        {P₁ ∈ D.Ω | tpsKernel ν P₀ Q * tpsLaplacianKernel ν P₁ Q +
          tpsKernel ν P₁ Q * tpsLaplacianKernel ν P₀ Q = 0} :=
      fun P₁ ⟨hP₁, _, _, hcr⟩ ↦ ⟨hP₁, hcr⟩
    refine measure_mono_null hsub1 ?_
    have hdisj : ∀ P₁ ∈ D.Ω, P₁ ∉ ({Q} : Set (EuclideanSpace ℝ (Fin 2))) :=
      fun P₁ hP₁ hPQ ↦ D.ne_of_mem_Ω_of_mem_Icc hP₁ (Set.Ioo_subset_Icc_self ht0)
        (Set.mem_singleton_iff.mp hPQ)
    have hF_an : AnalyticOnNhd ℝ
        (fun P₁ ↦ tpsKernel ν P₀ Q * tpsLaplacianKernel ν P₁ Q +
          tpsKernel ν P₁ Q * tpsLaplacianKernel ν P₀ Q) (Set.univ \ {Q}) :=
      (analyticOnNhd_const.mul
        ((analyticOnNhd_tpsLaplacianKernel hν Q).mono
          (fun x (hx : x ∈ Set.univ \ {Q}) ↦ hx.2))).add
        (((analyticOnNhd_tpsKernel hν Q).mono
          (fun x (hx : x ∈ Set.univ \ {Q}) ↦ hx.2)).mul analyticOnNhd_const)
    have hne : ∃ P₁ ∈ (Set.univ \ ({Q} : Set (EuclideanSpace ℝ (Fin 2)))),
        tpsKernel ν P₀ Q * tpsLaplacianKernel ν P₁ Q +
          tpsKernel ν P₁ Q * tpsLaplacianKernel ν P₀ Q ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hP₀_ne (eq_zero_at_zero_of_tps_cross_eq_zero hν Q analyticAt_const analyticAt_const
        (by norm_num : (0 : ℝ) < 1) fun h hh ↦
        hall (Q + h • unitVec0) ⟨trivial, add_smul_unitVec0_ne Q hh.1⟩)
    exact measure_Ω_eq_zero_of_analyticOnNhd_univ_sdiff
      D (Set.finite_singleton Q) hdisj hF_an hne
  have hsub : singularConfigSet D ν 2 1 ⊆ S₁ ∪ S₂ := by
    rintro ⟨P, t⟩ ⟨hP, ht, hdet⟩
    rw [det_kansaMatrix_two_one hν] at hdet
    rcases mul_eq_zero.mp hdet with hlap | hcr
    · exact Or.inl ⟨⟨hP, hlap⟩, trivial⟩
    · refine Or.inr ⟨hP, ht, ?_⟩
      dsimp only [cross, γ₀]
      rwa [Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self (ht 0))]
  exact measure_mono_null hsub (measure_union_null hS₁_null hS₂_null)

private lemma ae_gamma_ne_on_Ioo (D : AnalyticBoundaryDomain) :
    ∀ᵐ t : Fin 2 → ℝ ∂(MeasureTheory.Measure.pi fun _ : Fin 2 ↦
      MeasureTheory.volume.restrict (Set.Ioo D.a D.b)),
      D.γ (t 0) ≠ D.γ (t 1) := by
  let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := Set.piecewise (Set.Icc D.a D.b) D.γ 0
  have hγ₀_meas : Measurable γ₀ :=
    D.analyticOnNhd_γ.continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
  have hmeas := measurableSet_Ioo_fin_two_and D
    (isClosed_diagonal.measurableSet.preimage
      ((hγ₀_meas.comp (measurable_pi_apply 0)).prodMk (hγ₀_meas.comp (measurable_pi_apply 1))))
  have hnull : (MeasureTheory.Measure.pi fun _ : Fin 2 ↦
      MeasureTheory.volume.restrict (Set.Ioo D.a D.b))
      {t : Fin 2 → ℝ | t 0 ∈ Set.Ioo D.a D.b ∧ t 1 ∈ Set.Ioo D.a D.b ∧ γ₀ (t 0) = γ₀ (t 1)} =
      0 := by
    refine measure_pi_two_eq_zero
      (fun t₀ t₁ ↦ t₀ ∈ Set.Ioo D.a D.b ∧ t₁ ∈ Set.Ioo D.a D.b ∧ γ₀ t₀ = γ₀ t₁) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t₀ ht₀
    refine restrict_Ioo_measure_eq_zero D ?_
    have hsub : {t₁ ∈ Set.Ioo D.a D.b | t₀ ∈ Set.Ioo D.a D.b ∧ t₁ ∈ Set.Ioo D.a D.b ∧
          γ₀ t₀ = γ₀ t₁} ⊆
        {t₁ ∈ Set.Icc D.a D.b | D.γ t₁ = D.γ t₀} := by
      rintro t₁ ⟨ht₁, _, _, heq⟩
      dsimp only [γ₀] at heq
      rw [Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self ht₀),
        Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self ht₁)] at heq
      exact ⟨Set.Ioo_subset_Icc_self ht₁, heq.symm⟩
    exact measure_mono_null hsub
      ((D.analyticOnNhd_γ.finite_preimage_of_deriv_ne_zero
        D.a_lt_b D.regular_γ (D.γ t₀)).countable.measure_zero MeasureTheory.volume)
  have hae_eq : ∀ᵐ t : Fin 2 → ℝ ∂(MeasureTheory.Measure.pi fun _ : Fin 2 ↦
      MeasureTheory.volume.restrict (Set.Ioo D.a D.b)),
      ¬ (t 0 ∈ Set.Ioo D.a D.b ∧ t 1 ∈ Set.Ioo D.a D.b ∧ γ₀ (t 0) = γ₀ (t 1)) :=
    ae_iff.mpr (by simpa only [not_not] using hnull)
  filter_upwards [ae_mem_Ioo_fin_two D, hae_eq] with t ht hne heq
  refine hne ⟨ht 0, ht 1, ?_⟩
  dsimp only [γ₀]
  rw [Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self (ht 0)),
    Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self (ht 1)), heq]

/-- Almost-sure nonsingularity of the $(1, 2)$ TPS-Kansa collocation matrix (one interior point,
two boundary points). -/
theorem volume_singularConfigSet_one_two (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) :
    domainConfigMeasure D 1 2 (singularConfigSet D ν 1 2) = 0 := by
  let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := Set.piecewise (Set.Icc D.a D.b) D.γ 0
  have hγ₀_meas : Measurable γ₀ :=
    D.analyticOnNhd_γ.continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
  let T₁ : Set ((Fin 1 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → ℝ)) :=
    Set.univ ×ˢ {t : Fin 2 → ℝ | (∀ h, t h ∈ Set.Ioo D.a D.b) ∧
      tpsKernel ν (D.γ (t 0)) (D.γ (t 1)) = 0}
  have hT₁_null : domainConfigMeasure D 1 2 T₁ = 0 := by
    rw [domainConfigMeasure_def, MeasureTheory.Measure.prod_prod,
      measure_pi_zero_two_eq_zero D hν, mul_zero]
  let cross : (Fin 1 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → ℝ) → ℝ := fun pt ↦
    tpsKernel ν (pt.1 0) (γ₀ (pt.2 0)) * tpsLaplacianKernel ν (pt.1 0) (γ₀ (pt.2 1)) +
      tpsKernel ν (pt.1 0) (γ₀ (pt.2 1)) * tpsLaplacianKernel ν (pt.1 0) (γ₀ (pt.2 0))
  let T₂ : Set ((Fin 1 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → ℝ)) :=
    {pt | (∀ i, pt.1 i ∈ D.Ω) ∧ (∀ h, pt.2 h ∈ Set.Ioo D.a D.b) ∧ cross pt = 0}
  have hT₂_meas : MeasurableSet T₂ :=
    measurableSet_config_cross D ν 1 2
      ((measurable_pi_apply 0).comp measurable_fst) ((measurable_pi_apply 0).comp measurable_fst)
      (hγ₀_meas.comp ((measurable_pi_apply 0).comp measurable_snd))
      (hγ₀_meas.comp ((measurable_pi_apply 1).comp measurable_snd))
  have hT₂_null : domainConfigMeasure D 1 2 T₂ = 0 := by
    rw [domainConfigMeasure_def]
    refine prod_null_of_ae_snd_slice_null hT₂_meas ?_
    have hae_tps : ∀ᵐ t : Fin 2 → ℝ ∂(MeasureTheory.Measure.pi fun _ : Fin 2 ↦
        MeasureTheory.volume.restrict (Set.Ioo D.a D.b)),
        ¬ ((∀ h, t h ∈ Set.Ioo D.a D.b) ∧ tpsKernel ν (D.γ (t 0)) (D.γ (t 1)) = 0) :=
      ae_iff.mpr (by simpa only [not_not] using measure_pi_zero_two_eq_zero D hν)
    filter_upwards [ae_mem_Ioo_fin_two D, ae_gamma_ne_on_Ioo D, hae_tps] with
      t ht hγ_ne htps_ne
    let Q₀ : EuclideanSpace ℝ (Fin 2) := D.γ (t 0)
    let Q₁ : EuclideanSpace ℝ (Fin 2) := D.γ (t 1)
    have hsub1 : {P : Fin 1 → EuclideanSpace ℝ (Fin 2) | (P, t) ∈ T₂} ⊆
        {P : Fin 1 → EuclideanSpace ℝ (Fin 2) | P 0 ∈ {x |
          tpsKernel ν x Q₀ * tpsLaplacianKernel ν x Q₁ +
            tpsKernel ν x Q₁ * tpsLaplacianKernel ν x Q₀ = 0}} := by
      rintro P ⟨_, _, hcr⟩
      dsimp only [cross, γ₀] at hcr
      rw [Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self (ht 0)),
        Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self (ht 1))] at hcr
      exact hcr
    refine measure_mono_null hsub1 (measure_pi_one_eq_zero (restrict_Ω_measure_eq_zero D ?_))
    let T : Set (EuclideanSpace ℝ (Fin 2)) := {Q₀, Q₁}
    have hT_fin : T.Finite := (Set.finite_singleton Q₁).insert Q₀
    have hdisj : ∀ P ∈ D.Ω, P ∉ T := by
      rintro P hP (rfl | hmem)
      · exact D.ne_of_mem_Ω_of_mem_Icc hP (Set.Ioo_subset_Icc_self (ht 0)) rfl
      · exact D.ne_of_mem_Ω_of_mem_Icc hP (Set.Ioo_subset_Icc_self (ht 1))
          (Set.mem_singleton_iff.mp hmem)
    have hF_an : AnalyticOnNhd ℝ
        (fun P ↦ tpsKernel ν P Q₀ * tpsLaplacianKernel ν P Q₁ +
          tpsKernel ν P Q₁ * tpsLaplacianKernel ν P Q₀) (Set.univ \ T) := by
      have hsub0 : Set.univ \ T ⊆ {P | P ≠ Q₀} := fun P h hP ↦ h.2 (Or.inl hP)
      have hsub1' : Set.univ \ T ⊆ {P | P ≠ Q₁} :=
        fun P h hP ↦ h.2 (Or.inr (Set.mem_singleton_iff.mpr hP))
      exact (((analyticOnNhd_tpsKernel hν Q₀).mono hsub0).mul
        ((analyticOnNhd_tpsLaplacianKernel hν Q₁).mono hsub1')).add
        (((analyticOnNhd_tpsKernel hν Q₁).mono hsub1').mul
        ((analyticOnNhd_tpsLaplacianKernel hν Q₀).mono hsub0))
    have hne : ∃ P ∈ Set.univ \ T,
        tpsKernel ν P Q₀ * tpsLaplacianKernel ν P Q₁ +
          tpsKernel ν P Q₁ * tpsLaplacianKernel ν P Q₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      let φ : ℝ → ℝ := fun h ↦ tpsKernel ν (Q₀ + h • unitVec0) Q₁
      let ψ : ℝ → ℝ := fun h ↦ tpsLaplacianKernel ν (Q₀ + h • unitVec0) Q₁
      have hline_an : AnalyticAt ℝ (fun h : ℝ ↦ Q₀ + h • unitVec0) 0 :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hφ : AnalyticAt ℝ φ 0 :=
        ((analyticOnNhd_tpsKernel hν Q₁) Q₀ hγ_ne).comp_of_eq hline_an (by simp)
      have hψ : AnalyticAt ℝ ψ 0 :=
        ((analyticOnNhd_tpsLaplacianKernel hν Q₁) Q₀ hγ_ne).comp_of_eq hline_an (by simp)
      let ε : ℝ := min 1 ‖Q₀ - Q₁‖
      have hε : 0 < ε := lt_min one_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hγ_ne))
      have h0 : tpsKernel ν Q₀ Q₁ = 0 := by
        have hφ0 : φ 0 = 0 :=
          eq_zero_at_zero_of_tps_cross_eq_zero hν Q₀ hφ hψ hε fun h hh ↦ by
            have hne0 : Q₀ + h • unitVec0 ≠ Q₀ := add_smul_unitVec0_ne Q₀ hh.1
            have hne1 : Q₀ + h • unitVec0 ≠ Q₁ :=
              add_smul_unitVec0_ne_of_lt_norm hh.1.le (lt_of_lt_of_le hh.2 (min_le_right _ _))
            have hmemT : Q₀ + h • unitVec0 ∈ Set.univ \ T := by
              refine ⟨trivial, ?_⟩
              rintro (h' | h')
              · exact hne0 h'
              · exact hne1 (Set.mem_singleton_iff.mp h')
            dsimp only [φ, ψ]
            rw [add_comm]
            exact hall (Q₀ + h • unitVec0) hmemT
        simpa only [φ, zero_smul, add_zero] using hφ0
      exact htps_ne ⟨ht, h0⟩
    exact measure_Ω_eq_zero_of_analyticOnNhd_univ_sdiff D hT_fin hdisj hF_an hne
  have hsub : singularConfigSet D ν 1 2 ⊆ T₁ ∪ T₂ := by
    rintro ⟨P, t⟩ ⟨hP, ht, hdet⟩
    rw [det_kansaMatrix_one_two hν] at hdet
    rcases mul_eq_zero.mp hdet with htps | hcr
    · exact Or.inl ⟨trivial, ht, htps⟩
    · refine Or.inr ⟨hP, ht, ?_⟩
      dsimp only [cross, γ₀]
      rwa [Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self (ht 0)),
        Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self (ht 1))]
  exact measure_mono_null hsub (measure_union_null hT₁_null hT₂_null)

end Papers.arxiv_2403_06646
