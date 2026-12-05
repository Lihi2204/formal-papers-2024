module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher Hojny, "Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming", arXiv:2405.08379, https://arxiv.org/abs/2405.08379. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2405_08379.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Disk Packing, MILP/SAT Formulations, and Shifted Reflection Symmetry Examples

This module formalizes the concrete optimization examples and linear/Boolean symmetry formulations
from Christopher Hojny, *"Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming"* (`preprint_reflection_symmetries.tex`,
`arXiv:2405.08379v1`) under standard Lean axioms.

## Main declarations

- **Disk packing**: `diskXIdx`, `diskYIdx`, `diskRIdx`, `boxDiskPackingMINLP`, `diskPackingMINLP`,
  `shiftedDiskPackingMINLP`, `boxDiskPackingMINLP_isFeasible_iff`, `diskPerm`, `diskXRefl`,
  `diskYRefl`, `diskXYSwap`, `boxDiskPacking_isPermSymmetry_diskPerm`,
  `boxDiskPacking_isReflectionSymmetry_diskPerm`, `boxDiskPacking_reflAction_xRefl`,
  `boxDiskPacking_reflAction_yRefl`, `boxDiskPacking_isReflectionSymmetry_xRefl`,
  `boxDiskPacking_isReflectionSymmetry_yRefl`, `boxDiskPacking_isPermSymmetry_xySwap`,
  `diskPacking_isPermSymmetry_xySwap`, `shiftedDiskPacking_center_x`,
  `shiftedDiskPacking_reflAction_xRefl`, `ex2Perm`, `ex2Refl`, `ex2_isPermSymmetry`,
  `ex2_permAction_eq`, `ex2_isReflectionSymmetry`, `ex2_reflAction_eq`,
  `ex2_exists_feasible_pos_radius`.
- **MILP and SAT formulations**: `milpMINLP`, `IsMILPFormulationSymmetry`,
  `milpMINLP_isPermSymmetry_of_formulationSymmetry`, `illustrMILP`, `illustrPerm`, `illustrRefl`,
  `illustrMILP_isPermSymmetry`, `illustrMILP_isReflectionSymmetry`, `satClauseMINLP`,
  `satClauseMINLP_center`, `satVarRefl`, `satClauseMINLP_reflAction_varRefl`,
  `satClauseMINLP_isFeasible_iff`, `satClauseMINLP_isReflectionSymmetry`.
- **Shifted linear classification**: `sdgExampleMINLP`, `sdgExampleMINLP_center`, `sdgSym1`,
  `sdgSym2`, `sdgSym3`, `sdgExampleMINLP_isReflectionSymmetry_iff`.

## Source correspondence

Corresponds to `preprint_reflection_symmetries.tex`
(`arXiv:2405.08379v1`):
- Section 1, Example 1.1 (`\label{ex:geompack}`, lines 206–233), Section 2 shifted box
  (`[0, W] × [0, H]`, lines 419–427), and Section 6 square coordinate swap (lines 2364–2366).
- Section 2, Example 2.1 (`\label{ex:geompack2}`, lines 391–417): three-disk specialization; on
  line 407, for `π = (1, 3, 2)(4, 6, 5)` (`1 ↦ 3 ↦ 2 ↦ 1`), `(z_{π⁻¹(1)}, ..., z_{π⁻¹(7)})`
  evaluates to `(x_2, x_3, x_1, y_2, y_3, y_1, r)` (verified in `ex2_permAction_eq`).
- Section 3 MILP formulation symmetries (lines 606–620), Equation (3) (`\label{eq:exIllustr}`,
  lines 635–643), and SAT reflection formulation (lines 909–921).
- Section 4.1, Equation (4) (`\label{eq:exampleSDG}`, lines 1286–1293, 1669–1676).
-/

@[expose] public section

namespace Papers.arxiv_2405_08379

private theorem isPermSymmetry_of_forward {n m : ℕ} {P : MINLP n m} {π : Equiv.Perm (Fin n)}
    (hfwd : ∀ x, P.IsFeasible x → P.IsFeasible (permAction π x))
    (hbwd : ∀ x, P.IsFeasible x → P.IsFeasible (permAction π⁻¹ x))
    (hobj : ∀ x, P.obj (permAction π x) = P.obj x) : P.IsPermSymmetry π := by
  rw [MINLP.isPermSymmetry_iff, MINLP.isGeneralSymmetry_iff]
  exact ⟨fun x ↦ ⟨fun h ↦ permAction_inv_left π x ▸ hbwd (permAction π x) h, hfwd x⟩, hobj⟩

private theorem isReflectionSymmetry_of_involutive {n m : ℕ} {P : MINLP n m} {γ : SignedPerm n}
    (hinv : γ⁻¹ = γ) (hfwd : ∀ x, P.IsFeasible x → P.IsFeasible (reflAction P.center γ x))
    (hobj : ∀ x, P.obj (reflAction P.center γ x) = P.obj x) : P.IsReflectionSymmetry γ := by
  rw [MINLP.isReflectionSymmetry_iff, MINLP.isGeneralSymmetry_iff]
  refine ⟨fun x ↦ ⟨fun h ↦ ?_, hfwd x⟩, hobj⟩
  have h' := (hinv ▸ hfwd) (reflAction P.center γ x) h; rwa [reflAction_inv_left] at h'

private theorem forall_lt_perm_imp {n : ℕ} {R : Fin n → Fin n → Prop}
    (hsym : ∀ s t, R s t → R t s) (π : Equiv.Perm (Fin n))
    (h : ∀ s t : Fin n, s < t → R s t) : ∀ s t : Fin n, s < t → R (π s) (π t) := fun s t hst ↦ by
  rcases lt_trichotomy (π s) (π t) with hlt | heq | hgt
  · exact h (π s) (π t) hlt
  · exact absurd (π.injective heq) (ne_of_lt hst)
  · exact hsym (π t) (π s) (h (π t) (π s) hgt)

/-! ## Disk Packing in a Rectangular Box (Section 1 Example 1.1 & Section 2 Example 2.1) -/

/-- Variable index of the `x`-coordinate of disk `i` in `Fin (2 * D + 1)`. -/
def diskXIdx (D : ℕ) (i : Fin D) : Fin (2 * D + 1) := ⟨i.val, by omega⟩
/-- Variable index of the `y`-coordinate of disk `i` in `Fin (2 * D + 1)`. -/
def diskYIdx (D : ℕ) (i : Fin D) : Fin (2 * D + 1) := ⟨D + i.val, by omega⟩
/-- Variable index of the common disk radius `r` in `Fin (2 * D + 1)`. -/
def diskRIdx (D : ℕ) : Fin (2 * D + 1) := ⟨2 * D, by omega⟩
@[simp, grind =] lemma diskXIdx_val (D : ℕ) (i : Fin D) : (diskXIdx D i).val = i.val := rfl
@[simp, grind =] lemma diskYIdx_val (D : ℕ) (i : Fin D) : (diskYIdx D i).val = D + i.val := rfl
@[simp, grind =] lemma diskRIdx_val (D : ℕ) : (diskRIdx D).val = 2 * D := rfl

/-- Disk packing MINLP for `D` non-overlapping disks of common radius `r` in
`[xLo, xHi] × [yLo, yHi]`, maximizing `r` via linear objective `-r`. -/
def boxDiskPackingMINLP (D : ℕ) (xLo xHi yLo yHi : ℝ) : MINLP (2 * D + 1) (D * D + 4 * D) where
  c k := if k = diskRIdx D then -1 else 0
  g k z :=
    if hk : k.val < D * D then
      let p := finProdFinEquiv.symm ⟨k.val, hk⟩
      if p.1 < p.2 then 4 * (z (diskRIdx D)) ^ 2 -
        ((z (diskXIdx D p.1) - z (diskXIdx D p.2)) ^ 2 +
          (z (diskYIdx D p.1) - z (diskYIdx D p.2)) ^ 2) else 0
    else if hk1 : k.val < D * D + D then
      xLo + z (diskRIdx D) - z (diskXIdx D ⟨k.val - D * D, by omega⟩)
    else if hk2 : k.val < D * D + 2 * D then
      z (diskXIdx D ⟨k.val - (D * D + D), by omega⟩) + z (diskRIdx D) - xHi
    else if hk3 : k.val < D * D + 3 * D then
      yLo + z (diskRIdx D) - z (diskYIdx D ⟨k.val - (D * D + 2 * D), by omega⟩)
    else z (diskYIdx D ⟨k.val - (D * D + 3 * D), by omega⟩) + z (diskRIdx D) - yHi
  lower k := if k.val < D then (xLo : WithBot ℝ)
    else if k.val < 2 * D then (yLo : WithBot ℝ) else ((0 : ℝ) : WithBot ℝ)
  upper k := if k.val < D then (xHi : WithTop ℝ)
    else if k.val < 2 * D then (yHi : WithTop ℝ) else ⊤
  intVars := ∅

/-- Disk packing MINLP for `D` disks of radius `r` in `[-W / 2, W / 2] × [-H / 2, H / 2]`. -/
noncomputable def diskPackingMINLP (D : ℕ) (W H : ℝ) : MINLP (2 * D + 1) (D * D + 4 * D) :=
  boxDiskPackingMINLP D (-W / 2) (W / 2) (-H / 2) (H / 2)
/-- Disk packing MINLP for `D` disks of radius `r` in the shifted box `[0, W] × [0, H]`. -/
def shiftedDiskPackingMINLP (D : ℕ) (W H : ℝ) : MINLP (2 * D + 1) (D * D + 4 * D) :=
  boxDiskPackingMINLP D 0 W 0 H
lemma diskPackingMINLP_def (D : ℕ) (W H : ℝ) :
    diskPackingMINLP D W H = boxDiskPackingMINLP D (-W / 2) (W / 2) (-H / 2) (H / 2) := rfl
lemma shiftedDiskPackingMINLP_def (D : ℕ) (W H : ℝ) :
    shiftedDiskPackingMINLP D W H = boxDiskPackingMINLP D 0 W 0 H := rfl

/-- Objective value of `boxDiskPackingMINLP` equals `-r`. -/
@[simp, grind =] theorem boxDiskPackingMINLP_obj (D : ℕ) (xLo xHi yLo yHi : ℝ)
    (z : Fin (2 * D + 1) → ℝ) :
    (boxDiskPackingMINLP D xLo xHi yLo yHi).obj z = -z (diskRIdx D) := by
  rw [MINLP.obj_def]; simp [boxDiskPackingMINLP]
/-- Reflection center of `x_i` in `boxDiskPackingMINLP` is `(xLo + xHi) / 2`. -/
@[simp, grind =] theorem boxDiskPackingMINLP_center_x (D : ℕ) (xLo xHi yLo yHi : ℝ) (i : Fin D) :
    (boxDiskPackingMINLP D xLo xHi yLo yHi).center (diskXIdx D i) = (xLo + xHi) / 2 :=
  MINLP.center_coe_coe _ (by simp [boxDiskPackingMINLP, i.isLt])
    (by simp [boxDiskPackingMINLP, i.isLt])
/-- Reflection center of `y_i` in `boxDiskPackingMINLP` is `(yLo + yHi) / 2`. -/
@[simp, grind =] theorem boxDiskPackingMINLP_center_y (D : ℕ) (xLo xHi yLo yHi : ℝ) (i : Fin D) :
    (boxDiskPackingMINLP D xLo xHi yLo yHi).center (diskYIdx D i) = (yLo + yHi) / 2 :=
  MINLP.center_coe_coe _
    (by simp [boxDiskPackingMINLP, show ¬ D + i.val < D by omega, show D + i.val < 2 * D by omega])
    (by simp [boxDiskPackingMINLP, show ¬ D + i.val < D by omega, show D + i.val < 2 * D by omega])
/-- Reflection center of `r` in `boxDiskPackingMINLP` is `0`. -/
@[simp, grind =] theorem boxDiskPackingMINLP_center_r (D : ℕ) (xLo xHi yLo yHi : ℝ) :
    (boxDiskPackingMINLP D xLo xHi yLo yHi).center (diskRIdx D) = 0 :=
  MINLP.center_eq_zero_of_upper_eq_top _ (by simp [boxDiskPackingMINLP, show ¬ 2 * D < D by omega])

/-- Explicit geometric feasibility characterization of `boxDiskPackingMINLP` in terms of pairwise
non-overlap, boundary clearance by `r`, box containment, and `0 ≤ r`. -/
theorem boxDiskPackingMINLP_isFeasible_iff (D : ℕ) (xLo xHi yLo yHi : ℝ)
    (z : Fin (2 * D + 1) → ℝ) :
    (boxDiskPackingMINLP D xLo xHi yLo yHi).IsFeasible z ↔
      (∀ i j : Fin D, i < j → 4 * (z (diskRIdx D)) ^ 2 ≤
          (z (diskXIdx D i) - z (diskXIdx D j)) ^ 2 + (z (diskYIdx D i) - z (diskYIdx D j)) ^ 2) ∧
      (∀ i : Fin D, xLo + z (diskRIdx D) ≤ z (diskXIdx D i) ∧
        z (diskXIdx D i) ≤ xHi - z (diskRIdx D)) ∧
      (∀ i : Fin D, yLo + z (diskRIdx D) ≤ z (diskYIdx D i) ∧
        z (diskYIdx D i) ≤ yHi - z (diskRIdx D)) ∧
      (∀ i : Fin D, xLo ≤ z (diskXIdx D i) ∧ z (diskXIdx D i) ≤ xHi) ∧
      (∀ i : Fin D, yLo ≤ z (diskYIdx D i) ∧ z (diskYIdx D i) ≤ yHi) ∧ 0 ≤ z (diskRIdx D) := by
  rw [MINLP.isFeasible_iff]; constructor
  · rintro ⟨hg, hb, _⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · let k : Fin (D * D + 4 * D) := ⟨(finProdFinEquiv (i, j)).val, by omega⟩
      have hk := hg k; have hklt : k.val < D * D := (finProdFinEquiv (i, j)).isLt
      simp only [boxDiskPackingMINLP, hklt, ↓reduceDIte] at hk
      rw [show (⟨k.val, hklt⟩ : Fin (D * D)) = finProdFinEquiv (i, j) from Fin.ext rfl,
        finProdFinEquiv.symm_apply_apply] at hk
      simp only [hij, ↓reduceIte] at hk; linarith
    · linarith [show xLo + z (diskRIdx D) - z (diskXIdx D i) ≤ 0 by
        simpa [boxDiskPackingMINLP, show ¬ D * D + i.val < D * D by omega,
          show D * D + i.val < D * D + D by omega] using hg ⟨D * D + i.val, by omega⟩]
    · linarith [show z (diskXIdx D i) + z (diskRIdx D) - xHi ≤ 0 by
        simpa [boxDiskPackingMINLP, show ¬ D * D + D + i.val < D * D by omega,
          show ¬ D * D + D + i.val < D * D + D by omega,
          show D * D + D + i.val < D * D + 2 * D by omega] using hg ⟨D * D + D + i.val, by omega⟩]
    · linarith [show yLo + z (diskRIdx D) - z (diskYIdx D i) ≤ 0 by
        simpa [boxDiskPackingMINLP, show ¬ D * D + 2 * D + i.val < D * D by omega,
          show ¬ D * D + 2 * D + i.val < D * D + D by omega,
          show ¬ D * D + 2 * D + i.val < D * D + 2 * D by omega,
          show D * D + 2 * D + i.val < D * D + 3 * D by omega]
          using hg ⟨D * D + 2 * D + i.val, by omega⟩]
    · linarith [show z (diskYIdx D i) + z (diskRIdx D) - yHi ≤ 0 by
        simpa [boxDiskPackingMINLP, show ¬ D * D + 3 * D + i.val < D * D by omega,
          show ¬ D * D + 3 * D + i.val < D * D + D by omega,
          show ¬ D * D + 3 * D + i.val < D * D + 2 * D by omega,
          show ¬ D * D + 3 * D + i.val < D * D + 3 * D by omega]
          using hg ⟨D * D + 3 * D + i.val, by omega⟩]
    · simpa [boxDiskPackingMINLP, i.isLt] using hb (diskXIdx D i)
    · simpa [boxDiskPackingMINLP, show ¬ D + i.val < D by omega,
        show D + i.val < 2 * D by omega] using hb (diskYIdx D i)
    · simpa [boxDiskPackingMINLP, show ¬ 2 * D < D by omega] using (hb (diskRIdx D)).1
  · rintro ⟨hpair, hx, hy, hbx, hby, hr⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun _ h ↦ h.elim⟩
    · simp only [boxDiskPackingMINLP]; split_ifs with hk0 hlt hk1 hk2 hk3 <;>
        [linarith [hpair _ _ hlt]; exact le_rfl; linarith [(hx ⟨k.val - D * D, by omega⟩).1];
          linarith [(hx ⟨k.val - (D * D + D), by omega⟩).2];
          linarith [(hy ⟨k.val - (D * D + 2 * D), by omega⟩).1];
          linarith [(hy ⟨k.val - (D * D + 3 * D), by omega⟩).2]]
    · simp only [boxDiskPackingMINLP]; split_ifs with h1 h2
      · exact ⟨WithBot.coe_le_coe.mpr (hbx ⟨k.val, h1⟩).1,
          WithTop.coe_le_coe.mpr (hbx ⟨k.val, h1⟩).2⟩
      · have hi := hby ⟨k.val - D, by omega⟩
        rw [show diskYIdx D ⟨k.val - D, by omega⟩ = k from Fin.ext (by simp; omega)] at hi
        exact ⟨WithBot.coe_le_coe.mpr hi.1, WithTop.coe_le_coe.mpr hi.2⟩
      · rw [show k = diskRIdx D from Fin.ext (by simp; omega)]
        exact ⟨WithBot.coe_le_coe.mpr hr, le_top⟩

/-- Variable permutation on `Fin (2 * D + 1)` induced by `π : Equiv.Perm (Fin D)`, permuting
`x_i ↦ x_{π i}` and `y_i ↦ y_{π i}` while fixing `r`. -/
def diskPerm (D : ℕ) (π : Equiv.Perm (Fin D)) : Equiv.Perm (Fin (2 * D + 1)) :=
  let f (σ : Equiv.Perm (Fin D)) (k : Fin (2 * D + 1)) : Fin (2 * D + 1) :=
    if h1 : k.val < D then diskXIdx D (σ ⟨k.val, h1⟩)
    else if h2 : k.val < 2 * D then diskYIdx D (σ ⟨k.val - D, by omega⟩) else k
  have hf (σ : Equiv.Perm (Fin D)) (k : Fin (2 * D + 1)) : f σ⁻¹ (f σ k) = k := by
    by_cases h1 : k.val < D
    · simp only [f, h1, ↓reduceDIte, diskXIdx_val, Fin.is_lt, Fin.eta]; exact Fin.ext (by simp)
    · by_cases h2 : k.val < 2 * D
      · simp only [f, h1, h2, ↓reduceDIte, diskYIdx_val,
          show ¬ D + (σ ⟨k.val - D, by omega⟩).val < D by omega,
          show D + (σ ⟨k.val - D, by omega⟩).val < 2 * D by omega, Nat.add_sub_cancel_left,
          Fin.eta, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]; exact Fin.ext (by simp; omega)
      · simp [f, h1, h2]
  ⟨f π, f π⁻¹, hf π, fun k ↦ inv_inv π ▸ hf π⁻¹ k⟩

@[simp, grind =] lemma diskPerm_inv_x (D : ℕ) (π : Equiv.Perm (Fin D)) (i : Fin D) :
    (diskPerm D π)⁻¹ (diskXIdx D i) = diskXIdx D (π⁻¹ i) := by
  change (diskPerm D π).symm (diskXIdx D i) = _; simp [diskPerm, diskXIdx, i.isLt]
@[simp, grind =] lemma diskPerm_inv_y (D : ℕ) (π : Equiv.Perm (Fin D)) (i : Fin D) :
    (diskPerm D π)⁻¹ (diskYIdx D i) = diskYIdx D (π⁻¹ i) := by
  change (diskPerm D π).symm (diskYIdx D i) = _
  simp [diskPerm, show ¬ D + i.val < D by omega, show D + i.val < 2 * D by omega]
@[simp, grind =] lemma diskPerm_inv_r (D : ℕ) (π : Equiv.Perm (Fin D)) :
    (diskPerm D π)⁻¹ (diskRIdx D) = diskRIdx D := by
  change (diskPerm D π).symm (diskRIdx D) = _; simp [diskPerm, show ¬ 2 * D < D by omega]

/-- Signed permutation reflecting all `x`-coordinates of `D` disks while fixing `y` and `r`. -/
def diskXRefl (D : ℕ) : SignedPerm (2 * D + 1) := ⟨1, fun k ↦ decide (k.val < D)⟩
/-- Signed permutation reflecting all `y`-coordinates of `D` disks while fixing `x` and `r`. -/
def diskYRefl (D : ℕ) : SignedPerm (2 * D + 1) :=
  ⟨1, fun k ↦ decide (D ≤ k.val ∧ k.val < 2 * D)⟩

/-- Involution on `Fin (2 * D + 1)` swapping `x_i` and `y_i` for every disk `i` while fixing `r`. -/
def diskXYSwap (D : ℕ) : Equiv.Perm (Fin (2 * D + 1)) :=
  let f (k : Fin (2 * D + 1)) : Fin (2 * D + 1) :=
    if h1 : k.val < D then diskYIdx D ⟨k.val, h1⟩
    else if h2 : k.val < 2 * D then diskXIdx D ⟨k.val - D, by omega⟩ else k
  have hf (k : Fin (2 * D + 1)) : f (f k) = k := by
    by_cases h1 : k.val < D
    · simp only [f, h1, ↓reduceDIte, diskYIdx_val, show ¬ D + k.val < D by omega,
        show D + k.val < 2 * D by omega]; exact Fin.ext (by simp)
    · by_cases h2 : k.val < 2 * D
      · simp only [f, h1, h2, ↓reduceDIte, diskXIdx_val, show k.val - D < D by omega]
        exact Fin.ext (by simp; omega)
      · simp [f, h1, h2]
  ⟨f, f, hf, hf⟩

@[simp, grind =] lemma diskXYSwap_inv_x (D : ℕ) (i : Fin D) :
    (diskXYSwap D)⁻¹ (diskXIdx D i) = diskYIdx D i := by
  change (diskXYSwap D).symm (diskXIdx D i) = _; simp [diskXYSwap, diskXIdx, diskYIdx, i.isLt]
@[simp, grind =] lemma diskXYSwap_inv_y (D : ℕ) (i : Fin D) :
    (diskXYSwap D)⁻¹ (diskYIdx D i) = diskXIdx D i := by
  change (diskXYSwap D).symm (diskYIdx D i) = _
  simp only [diskXYSwap, Equiv.coe_fn_symm_mk, diskYIdx_val, show ¬ D + i.val < D by omega,
    show D + i.val < 2 * D by omega, ↓reduceDIte]; exact Fin.ext (by simp)
@[simp, grind =] lemma diskXYSwap_inv_r (D : ℕ) :
    (diskXYSwap D)⁻¹ (diskRIdx D) = diskRIdx D := by
  change (diskXYSwap D).symm (diskRIdx D) = _; simp [diskXYSwap, show ¬ 2 * D < D by omega]

private lemma diskPerm_fwd (D : ℕ) (xLo xHi yLo yHi : ℝ) (π : Equiv.Perm (Fin D))
    (z : Fin (2 * D + 1) → ℝ) (hz : (boxDiskPackingMINLP D xLo xHi yLo yHi).IsFeasible z) :
    (boxDiskPackingMINLP D xLo xHi yLo yHi).IsFeasible (permAction (diskPerm D π) z) := by
  rw [boxDiskPackingMINLP_isFeasible_iff] at hz ⊢; obtain ⟨hpair, hx, hy, hbx, hby, hr⟩ := hz
  simp only [permAction_apply, diskPerm_inv_x, diskPerm_inv_y, diskPerm_inv_r]
  exact ⟨forall_lt_perm_imp (fun _ _ hst ↦ by linarith) π⁻¹ hpair,
    fun i ↦ hx (π⁻¹ i), fun i ↦ hy (π⁻¹ i), fun i ↦ hbx (π⁻¹ i), fun i ↦ hby (π⁻¹ i), hr⟩

/-- Every disk permutation `diskPerm D π` is a permutation symmetry of `boxDiskPackingMINLP`. -/
theorem boxDiskPacking_isPermSymmetry_diskPerm (D : ℕ) (xLo xHi yLo yHi : ℝ)
    (π : Equiv.Perm (Fin D)) :
    (boxDiskPackingMINLP D xLo xHi yLo yHi).IsPermSymmetry (diskPerm D π) :=
  have hinv_eq : (diskPerm D π)⁻¹ = diskPerm D π⁻¹ := rfl
  isPermSymmetry_of_forward (diskPerm_fwd D xLo xHi yLo yHi π)
    (hinv_eq ▸ diskPerm_fwd D xLo xHi yLo yHi π⁻¹) (fun z ↦ by simp)

/-- Embedding `diskPerm D π` via `signedPermOfPerm` yields a reflection symmetry of
`boxDiskPackingMINLP` whose domain-centered action agrees with `permAction (diskPerm D π)`. -/
theorem boxDiskPacking_isReflectionSymmetry_diskPerm (D : ℕ) (xLo xHi yLo yHi : ℝ)
    (π : Equiv.Perm (Fin D)) :
    (boxDiskPackingMINLP D xLo xHi yLo yHi).IsReflectionSymmetry
      (signedPermOfPerm (diskPerm D π)) := by
  have hact (z : Fin (2 * D + 1) → ℝ) : reflAction (boxDiskPackingMINLP D xLo xHi yLo yHi).center
      (signedPermOfPerm (diskPerm D π)) z = permAction (diskPerm D π) z := by
    ext k; simp only [reflAction_apply, SignedPerm.inv_sign, signedPermOfPerm_sign,
      Bool.false_eq_true, ↓reduceIte, one_mul, SignedPerm.inv_perm, signedPermOfPerm_perm,
      permAction_apply]
    by_cases h1 : k.val < D
    · rw [show k = diskXIdx D ⟨k.val, h1⟩ from Fin.ext rfl, diskPerm_inv_x,
        boxDiskPackingMINLP_center_x, boxDiskPackingMINLP_center_x]; ring
    · by_cases h2 : k.val < 2 * D
      · rw [show k = diskYIdx D ⟨k.val - D, by omega⟩ from Fin.ext (by simp; omega),
          diskPerm_inv_y, boxDiskPackingMINLP_center_y, boxDiskPackingMINLP_center_y]; ring
      · rw [show k = diskRIdx D from Fin.ext (by simp; omega), diskPerm_inv_r,
          boxDiskPackingMINLP_center_r]; ring
  have hp := (MINLP.isGeneralSymmetry_iff _ _).mp
    ((MINLP.isPermSymmetry_iff _ _).mp (boxDiskPacking_isPermSymmetry_diskPerm D xLo xHi yLo yHi π))
  rw [MINLP.isReflectionSymmetry_iff, MINLP.isGeneralSymmetry_iff]
  exact ⟨fun z ↦ hact z ▸ hp.1 z, fun z ↦ (hact z).symm ▸ hp.2 z⟩

/-- Coordinate evaluation of `diskXRefl D` under `reflAction` on `boxDiskPackingMINLP`. -/
theorem boxDiskPacking_reflAction_xRefl (D : ℕ) (xLo xHi yLo yHi : ℝ) (z : Fin (2 * D + 1) → ℝ) :
    (∀ i : Fin D, reflAction (boxDiskPackingMINLP D xLo xHi yLo yHi).center (diskXRefl D) z
        (diskXIdx D i) = xLo + xHi - z (diskXIdx D i)) ∧
    (∀ i : Fin D, reflAction (boxDiskPackingMINLP D xLo xHi yLo yHi).center (diskXRefl D) z
        (diskYIdx D i) = z (diskYIdx D i)) ∧
    reflAction (boxDiskPackingMINLP D xLo xHi yLo yHi).center (diskXRefl D) z (diskRIdx D) =
      z (diskRIdx D) :=
  ⟨fun i ↦ by simp [diskXRefl, i.isLt]; ring,
    fun i ↦ by simp [diskXRefl, show ¬ D + i.val < D by omega],
    by simp [diskXRefl, show ¬ 2 * D < D by omega]⟩

/-- Coordinate evaluation of `diskYRefl D` under `reflAction` on `boxDiskPackingMINLP`. -/
theorem boxDiskPacking_reflAction_yRefl (D : ℕ) (xLo xHi yLo yHi : ℝ) (z : Fin (2 * D + 1) → ℝ) :
    (∀ i : Fin D, reflAction (boxDiskPackingMINLP D xLo xHi yLo yHi).center (diskYRefl D) z
        (diskXIdx D i) = z (diskXIdx D i)) ∧
    (∀ i : Fin D, reflAction (boxDiskPackingMINLP D xLo xHi yLo yHi).center (diskYRefl D) z
        (diskYIdx D i) = yLo + yHi - z (diskYIdx D i)) ∧
    reflAction (boxDiskPackingMINLP D xLo xHi yLo yHi).center (diskYRefl D) z (diskRIdx D) =
      z (diskRIdx D) :=
  ⟨fun i ↦ by simp [diskYRefl, show ¬ D ≤ i.val by omega],
    fun i ↦ by
      have hc : decide (D ≤ D + i.val ∧ D + i.val < 2 * D) = true :=
        decide_eq_true ⟨by omega, by omega⟩
      simp only [reflAction_apply, SignedPerm.inv_sign, SignedPerm.inv_perm, diskYRefl, inv_one,
        Equiv.Perm.one_apply, diskYIdx_val, hc, ↓reduceIte, boxDiskPackingMINLP_center_y]; ring,
    by simp only [reflAction_apply, SignedPerm.inv_sign, SignedPerm.inv_perm, diskYRefl, inv_one,
      Equiv.Perm.one_apply, diskRIdx_val, show ¬ (D ≤ 2 * D ∧ 2 * D < 2 * D) by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]; ring⟩

/-- Reflecting all `x`-coordinates across `(xLo + xHi) / 2` is a reflection symmetry. -/
theorem boxDiskPacking_isReflectionSymmetry_xRefl (D : ℕ) (xLo xHi yLo yHi : ℝ) :
    (boxDiskPackingMINLP D xLo xHi yLo yHi).IsReflectionSymmetry (diskXRefl D) := by
  refine isReflectionSymmetry_of_involutive (by ext k <;> simp [diskXRefl]) (fun z hz ↦ ?_)
    (fun z ↦ by rw [boxDiskPackingMINLP_obj, boxDiskPackingMINLP_obj,
      (boxDiskPacking_reflAction_xRefl D xLo xHi yLo yHi z).2.2])
  obtain ⟨hx_act, hy_act, hr_act⟩ := boxDiskPacking_reflAction_xRefl D xLo xHi yLo yHi z
  rw [boxDiskPackingMINLP_isFeasible_iff] at hz ⊢; obtain ⟨hpair, hx, hy, hbx, hby, hr⟩ := hz
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ (hy_act i).symm ▸ hr_act.symm ▸ hy i,
    fun i ↦ ?_, fun i ↦ (hy_act i).symm ▸ hby i, hr_act ▸ hr⟩
  · rw [hx_act i, hx_act j, hy_act i, hy_act j, hr_act]; nlinarith [hpair i j hij]
  · rw [hx_act i, hr_act]; exact ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩
  · rw [hx_act i]; exact ⟨by linarith [(hbx i).2], by linarith [(hbx i).1]⟩

/-- Reflecting all `y`-coordinates across `(yLo + yHi) / 2` is a reflection symmetry. -/
theorem boxDiskPacking_isReflectionSymmetry_yRefl (D : ℕ) (xLo xHi yLo yHi : ℝ) :
    (boxDiskPackingMINLP D xLo xHi yLo yHi).IsReflectionSymmetry (diskYRefl D) := by
  refine isReflectionSymmetry_of_involutive (by ext k <;> simp [diskYRefl]) (fun z hz ↦ ?_)
    (fun z ↦ by rw [boxDiskPackingMINLP_obj, boxDiskPackingMINLP_obj,
      (boxDiskPacking_reflAction_yRefl D xLo xHi yLo yHi z).2.2])
  obtain ⟨hx_act, hy_act, hr_act⟩ := boxDiskPacking_reflAction_yRefl D xLo xHi yLo yHi z
  rw [boxDiskPackingMINLP_isFeasible_iff] at hz ⊢; obtain ⟨hpair, hx, hy, hbx, hby, hr⟩ := hz
  refine ⟨fun i j hij ↦ ?_, fun i ↦ (hx_act i).symm ▸ hr_act.symm ▸ hx i, fun i ↦ ?_,
    fun i ↦ (hx_act i).symm ▸ hbx i, fun i ↦ ?_, hr_act ▸ hr⟩
  · rw [hx_act i, hx_act j, hy_act i, hy_act j, hr_act]; nlinarith [hpair i j hij]
  · rw [hy_act i, hr_act]; exact ⟨by linarith [(hy i).2], by linarith [(hy i).1]⟩
  · rw [hy_act i]; exact ⟨by linarith [(hby i).2], by linarith [(hby i).1]⟩

/-- On `[a, b] × [a, b]`, swapping `x` and `y` coordinates is a permutation symmetry. -/
theorem boxDiskPacking_isPermSymmetry_xySwap (D : ℕ) (a b : ℝ) :
    (boxDiskPackingMINLP D a b a b).IsPermSymmetry (diskXYSwap D) := by
  have hinv : (diskXYSwap D)⁻¹ = diskXYSwap D := rfl
  have hfwd (z : Fin (2 * D + 1) → ℝ) (hz : (boxDiskPackingMINLP D a b a b).IsFeasible z) :
      (boxDiskPackingMINLP D a b a b).IsFeasible (permAction (diskXYSwap D) z) := by
    rw [boxDiskPackingMINLP_isFeasible_iff] at hz ⊢; obtain ⟨hpair, hx, hy, hbx, hby, hr⟩ := hz
    simp only [permAction_apply, diskXYSwap_inv_x, diskXYSwap_inv_y, diskXYSwap_inv_r]
    exact ⟨fun i j hij ↦ by linarith [hpair i j hij], hy, hx, hby, hbx, hr⟩
  exact isPermSymmetry_of_forward hfwd (hinv ▸ hfwd) (fun z ↦ by simp)

/-- For `W = H`, `diskXYSwap D` is a permutation symmetry of `diskPackingMINLP D W H`. -/
theorem diskPacking_isPermSymmetry_xySwap (D : ℕ) {W H : ℝ} (hWH : W = H) :
    (diskPackingMINLP D W H).IsPermSymmetry (diskXYSwap D) :=
  hWH ▸ boxDiskPacking_isPermSymmetry_xySwap D (-W / 2) (W / 2)

/-- In `[0, W] × [0, H]`, the reflection center of every `x_i` is `W / 2`. -/
theorem shiftedDiskPacking_center_x (D : ℕ) (W H : ℝ) (i : Fin D) :
    (shiftedDiskPackingMINLP D W H).center (diskXIdx D i) = W / 2 := by
  rw [shiftedDiskPackingMINLP_def, boxDiskPackingMINLP_center_x]; ring

/-- In `[0, W] × [0, H]`, `diskXRefl D` maps every `x_i` to `W - x_i`. -/
theorem shiftedDiskPacking_reflAction_xRefl (D : ℕ) (W H : ℝ) (z : Fin (2 * D + 1) → ℝ)
    (i : Fin D) : reflAction (shiftedDiskPackingMINLP D W H).center (diskXRefl D) z (diskXIdx D i) =
      W - z (diskXIdx D i) := by
  rw [shiftedDiskPackingMINLP_def, (boxDiskPacking_reflAction_xRefl D 0 W 0 H z).1 i]; ring

/-- Three-disk cyclic permutation `π = (1, 3, 2)(4, 6, 5)` on `Fin 7`. -/
def ex2Perm : Equiv.Perm (Fin 7) := diskPerm 3 (Equiv.swap 0 1 * Equiv.swap 0 2)
/-- Three-disk `x`-coordinate reflection `γ = (1, -1)(2, -2)(3, -3)` on `Fin 7`. -/
def ex2Refl : SignedPerm 7 := diskXRefl 3
/-- `ex2Perm` is a permutation symmetry of `diskPackingMINLP 3 W H`. -/
theorem ex2_isPermSymmetry (W H : ℝ) : (diskPackingMINLP 3 W H).IsPermSymmetry ex2Perm :=
  boxDiskPacking_isPermSymmetry_diskPerm 3 (-W / 2) (W / 2) (-H / 2) (H / 2) _

/-- Coordinate formula for `permAction ex2Perm z` on `z = (x_1, x_2, x_3, y_1, y_2, y_3, r)`. -/
theorem ex2_permAction_eq (z : Fin 7 → ℝ) :
    permAction ex2Perm z = ![z 1, z 2, z 0, z 4, z 5, z 3, z 6] := by
  funext k; revert k; simp [Fin.forall_fin_succ, ex2Perm, permAction_apply, diskPerm,
    Equiv.swap_apply_def, diskXIdx, diskYIdx]

/-- `ex2Refl` is a reflection symmetry of `diskPackingMINLP 3 W H`. -/
theorem ex2_isReflectionSymmetry (W H : ℝ) :
    (diskPackingMINLP 3 W H).IsReflectionSymmetry ex2Refl :=
  boxDiskPacking_isReflectionSymmetry_xRefl 3 (-W / 2) (W / 2) (-H / 2) (H / 2)

/-- Coordinate formula for `reflAction (diskPackingMINLP 3 W H).center ex2Refl z`. -/
theorem ex2_reflAction_eq (W H : ℝ) (z : Fin 7 → ℝ) :
    reflAction (diskPackingMINLP 3 W H).center ex2Refl z =
      ![-z 0, -z 1, -z 2, z 3, z 4, z 5, z 6] := by
  obtain ⟨hx, hy, hr⟩ := boxDiskPacking_reflAction_xRefl 3 (-W / 2) (W / 2) (-H / 2) (H / 2) z
  have hx' (i : Fin 3) : reflAction (diskPackingMINLP 3 W H).center ex2Refl z (diskXIdx 3 i) =
      -z (diskXIdx 3 i) := by rw [diskPackingMINLP_def, ex2Refl, hx i]; ring
  funext k; revert k
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨hx' 0, hx' 1, hx' 2, hy 0, hy 1, hy 2, hr, trivial⟩

/-- Non-degenerate 3-disk packing witness in `[-3, 3] × [-2, 2]` with `r = 1`. -/
theorem ex2_exists_feasible_pos_radius :
    ∃ z : Fin 7 → ℝ, (diskPackingMINLP 3 6 4).IsFeasible z ∧ 0 < z (diskRIdx 3) ∧
      permAction ex2Perm z ≠ z ∧ reflAction (diskPackingMINLP 3 6 4).center ex2Refl z ≠ z := by
  refine ⟨![-2, 0, 2, 0, 0, 0, 1], ?_, by norm_num [diskRIdx],
    fun h ↦ by have h0 := congrFun h 0; rw [ex2_permAction_eq] at h0; norm_num at h0,
    fun h ↦ by have h0 := congrFun h 0; rw [ex2_reflAction_eq] at h0; norm_num at h0⟩
  rw [diskPackingMINLP_def, boxDiskPackingMINLP_isFeasible_iff]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff]; norm_num [diskXIdx, diskYIdx, diskRIdx]

/-! ## MILP Formulation Symmetries, Equation (3), and SAT Reflection Formulation (Section 3) -/

/-- Mixed-integer linear program `min { ⟨c, x⟩ : A x ≤ b, x_j ∈ ℤ (j ∈ intVars), x ∈ ℝ^n }`
represented as an `MINLP n m` with unbounded box bounds `⊥` and `⊤`. -/
def milpMINLP {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (intVars : Set (Fin n)) : MINLP n m :=
  ⟨c, fun k x ↦ (∑ j, A k j * x j) - b k, fun _ ↦ ⊥, fun _ ↦ ⊤, intVars⟩

/-- Formulation symmetry predicate for `(A, b, c, intVars)`. -/
def IsMILPFormulationSymmetry {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (intVars : Set (Fin n)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ π' : Equiv.Perm (Fin m), permAction π c = c ∧ permAction π' b = b ∧
    (∀ i j, A (π' i) (π j) = A i j) ∧ ∀ j, π j ∈ intVars ↔ j ∈ intVars

@[simp, grind =] lemma isMILPFormulationSymmetry_iff {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (intVars : Set (Fin n)) (π : Equiv.Perm (Fin n)) :
    IsMILPFormulationSymmetry A b c intVars π ↔
      ∃ π' : Equiv.Perm (Fin m), permAction π c = c ∧ permAction π' b = b ∧
        (∀ i j, A (π' i) (π j) = A i j) ∧ ∀ j, π j ∈ intVars ↔ j ∈ intVars := Iff.rfl

/-- Every formulation symmetry `π` is a permutation symmetry of `milpMINLP A b c intVars`. -/
theorem milpMINLP_isPermSymmetry_of_formulationSymmetry {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {intVars : Set (Fin n)} {π : Equiv.Perm (Fin n)}
    (h : IsMILPFormulationSymmetry A b c intVars π) :
    (milpMINLP A b c intVars).IsPermSymmetry π := by
  obtain ⟨π', hc, hb, hA, hint⟩ := h
  have hcj (j : Fin n) : c (π j) = c j := by simpa [permAction_apply] using (congrFun hc (π j)).symm
  have hbi (i : Fin m) : b (π' i) = b i := by
    simpa [permAction_apply] using (congrFun hb (π' i)).symm
  have hg_eq (i : Fin m) (x : Fin n → ℝ) :
      (∑ k, A (π' i) k * x (π⁻¹ k)) - b (π' i) = (∑ j, A i j * x j) - b i := by
    rw [hbi i, ← Equiv.sum_comp π (fun k ↦ A (π' i) k * x (π⁻¹ k))]; simp [hA i]
  rw [MINLP.isPermSymmetry_iff, MINLP.isGeneralSymmetry_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [MINLP.isFeasible_iff, milpMINLP, bot_le, le_top, and_self, implies_true, true_and,
      permAction_apply]
    refine and_congr ⟨fun hg i ↦ hg_eq i x ▸ hg (π' i), fun hg k ↦ ?_⟩
      ⟨fun hi j hj ↦ by simpa using hi (π j) ((hint j).mpr hj),
        fun hi k hk ↦ hi (π⁻¹ k) ((hint (π⁻¹ k)).mp (by simpa using hk))⟩
    have hk := hg (π'⁻¹ k); have hinv : π' (π'⁻¹ k) = k := π'.apply_symm_apply k
    rwa [← hg_eq (π'⁻¹ k) x, hinv] at hk
  · simp only [MINLP.obj_def, milpMINLP, permAction_apply]
    rw [← Equiv.sum_comp π (fun k ↦ c k * x (π⁻¹ k))]; simp [hcj]

/-- Four-variable, three-constraint illustrative linear program minimizing
`x_1 - x_2 + 2 x_3 + 2 x_4` subject to `x_3 + x_4 ≤ 1`, `-x_1 + x_2 + 3 x_3 ≤ 4`, and
`-x_1 + x_2 + 3 x_4 ≤ 4` on `ℝ^4`. -/
def illustrMILP : MINLP 4 3 :=
  ⟨![1, -1, 2, 2], (fun
    | 0 => fun x ↦ x 2 + x 3 - 1
    | 1 => fun x ↦ -x 0 + x 1 + 3 * x 2 - 4
    | 2 => fun x ↦ -x 0 + x 1 + 3 * x 3 - 4), fun _ ↦ ⊥, fun _ ↦ ⊤, ∅⟩

/-- Variable permutation `(3, 4)` (0-indexed: `Equiv.swap 2 3`) of `illustrMILP`. -/
def illustrPerm : Equiv.Perm (Fin 4) := Equiv.swap 2 3
/-- Signed permutation `(1, -2)(2, -1)` (0-indexed: swapping `0` and `1` with negation). -/
def illustrRefl : SignedPerm 4 := ⟨Equiv.swap 0 1, fun i ↦ i == 0 || i == 1⟩
@[simp, grind =] theorem illustrMILP_center (i : Fin 4) : illustrMILP.center i = 0 :=
  MINLP.center_eq_zero_of_lower_eq_bot _ rfl

/-- `illustrPerm` is a permutation symmetry of `illustrMILP`. -/
theorem illustrMILP_isPermSymmetry : illustrMILP.IsPermSymmetry illustrPerm := by
  let A : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of ![![0, 0, 1, 1], ![-1, 1, 3, 0], ![-1, 1, 0, 3]]
  rw [show illustrMILP = milpMINLP A ![1, 4, 4] ![1, -1, 2, 2] ∅ from MINLP.ext rfl
    (funext fun i ↦ funext fun x ↦ by fin_cases i <;> simp [illustrMILP, milpMINLP, A,
      Fin.sum_univ_four]) rfl rfl rfl]
  exact milpMINLP_isPermSymmetry_of_formulationSymmetry ⟨Equiv.swap 1 2,
    funext fun j ↦ by revert j; simp [Fin.forall_fin_succ, permAction_apply, illustrPerm,
      Equiv.swap_apply_def],
    funext fun i ↦ by revert i; simp [Fin.forall_fin_succ, permAction_apply, Equiv.swap_apply_def],
    by simp [Fin.forall_fin_succ, A, illustrPerm, Equiv.swap_apply_def], fun _ ↦ Iff.rfl⟩

/-- `illustrRefl` is a reflection symmetry of `illustrMILP`. -/
theorem illustrMILP_isReflectionSymmetry : illustrMILP.IsReflectionSymmetry illustrRefl := by
  have hinv : illustrRefl⁻¹ = illustrRefl :=
    SignedPerm.ext (by simp [illustrRefl]) (funext fun i ↦ by revert i; decide)
  have hcoord (x : Fin 4 → ℝ) :
      reflAction illustrMILP.center illustrRefl x = ![-x 1, -x 0, x 2, x 3] := by
    funext i; revert i; simp [Fin.forall_fin_succ, reflAction_apply, illustrRefl,
      illustrMILP_center, Equiv.swap_apply_def]
  refine isReflectionSymmetry_of_involutive hinv (fun x hx ↦ ?_) (fun x ↦ ?_)
  · rw [MINLP.isFeasible_iff] at hx ⊢; rw [hcoord x]
    refine ⟨?_, fun _ ↦ ⟨bot_le, le_top⟩, fun _ h ↦ h.elim⟩
    have h0 := hx.1 0; have h1 := hx.1 1; have h2 := hx.1 2
    simp only [illustrMILP] at h0 h1 h2; simp only [Fin.forall_fin_succ, IsEmpty.forall_iff]
    refine ⟨?_, ?_, ?_, trivial⟩ <;> { simp only [illustrMILP]; norm_num; linarith }
  · rw [hcoord x, MINLP.obj_def, MINLP.obj_def, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [illustrMILP]; norm_num; ring

/-- Pure-feasibility mixed-integer linear formulation of a SAT formula on `n` binary variables
`x_j ∈ [0, 1] ∩ ℤ` and `m` clauses `(posLits i, negLits i)` with zero objective. -/
def satClauseMINLP {n m : ℕ} (posLits negLits : Fin m → Finset (Fin n)) : MINLP n m :=
  ⟨fun _ ↦ 0, fun i x ↦ 1 - ((∑ j ∈ posLits i, x j) + ∑ j ∈ negLits i, (1 - x j)),
    fun _ ↦ ((0 : ℝ) : WithBot ℝ), fun _ ↦ ((1 : ℝ) : WithTop ℝ), Set.univ⟩
/-- Every binary variable `x_j ∈ [0, 1]` in `satClauseMINLP` has reflection center `1 / 2`. -/
@[simp, grind =] theorem satClauseMINLP_center {n m : ℕ}
    (posLits negLits : Fin m → Finset (Fin n)) (j : Fin n) :
    (satClauseMINLP posLits negLits).center j = 1 / 2 := by
  linarith [(satClauseMINLP posLits negLits).center_coe_coe (i := j) (a := 0) (b := 1) rfl rfl]
/-- Signed permutation reflecting variable `j` (`x_j ↦ 1 - x_j`) while fixing all other indices. -/
def satVarRefl {n : ℕ} (j : Fin n) : SignedPerm n := ⟨1, fun k ↦ k == j⟩

/-- Reflecting coordinate `j` in `satClauseMINLP` maps `x_j ↦ 1 - x_j` and fixes `x_k` (`k ≠ j`). -/
theorem satClauseMINLP_reflAction_varRefl {n m : ℕ} (posLits negLits : Fin m → Finset (Fin n))
    (j : Fin n) (x : Fin n → ℝ) :
    reflAction (satClauseMINLP posLits negLits).center (satVarRefl j) x j = 1 - x j ∧
      ∀ k, k ≠ j → reflAction (satClauseMINLP posLits negLits).center (satVarRefl j) x k = x k :=
  ⟨by simp [satVarRefl]; ring, fun k hk ↦ by simp [satVarRefl, hk]⟩

/-- Feasibility of `x` for `satClauseMINLP posLits negLits` is equivalent to `x j ∈ {0, 1}` for all
`j` and `1 ≤ (∑ j ∈ posLits i, x j) + ∑ j ∈ negLits i, (1 - x j)` for all `i`. -/
theorem satClauseMINLP_isFeasible_iff {n m : ℕ} (posLits negLits : Fin m → Finset (Fin n))
    (x : Fin n → ℝ) :
    (satClauseMINLP posLits negLits).IsFeasible x ↔
      (∀ i, 1 ≤ (∑ j ∈ posLits i, x j) + ∑ j ∈ negLits i, (1 - x j)) ∧
        ∀ j, x j = 0 ∨ x j = 1 := by
  rw [MINLP.isFeasible_iff]
  refine ⟨fun ⟨hg, hb, hi⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
    fun ⟨hc, hbin⟩ ↦ ⟨fun i ↦ by simp only [satClauseMINLP]; linarith [hc i], fun j ↦ ?_,
      fun j _ ↦ (hbin j).elim (fun h ↦ ⟨0, by simp [h]⟩) (fun h ↦ ⟨1, by simp [h]⟩)⟩⟩
  · have hgi := hg i; simp only [satClauseMINLP] at hgi; linarith
  · obtain ⟨z, hz⟩ := hi j (Set.mem_univ j); have hbj := hb j
    simp only [satClauseMINLP, hz, WithBot.coe_le_coe, WithTop.coe_le_coe] at hbj
    have hz01 : (0 : ℤ) ≤ z ∧ z ≤ 1 := ⟨by exact_mod_cast hbj.1, by exact_mod_cast hbj.2⟩
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp [hz]
  · simp only [satClauseMINLP, WithBot.coe_le_coe, WithTop.coe_le_coe]
    rcases hbin j with hj | hj <;> { rw [hj]; norm_num }

/-- Any signed permutation `γ : SignedPerm n` admitting a clause permutation `π'` that maps
positive and negative literal sets compatibly with `γ`'s signs is a reflection symmetry of
`satClauseMINLP posLits negLits`. -/
theorem satClauseMINLP_isReflectionSymmetry {n m : ℕ}
    (posLits negLits : Fin m → Finset (Fin n)) (γ : SignedPerm n)
    (hclause : ∃ π' : Equiv.Perm (Fin m), ∀ i j,
      (γ.perm j ∈ posLits (π' i) ↔ if γ.sign j then j ∈ negLits i else j ∈ posLits i) ∧
        (γ.perm j ∈ negLits (π' i) ↔ if γ.sign j then j ∈ posLits i else j ∈ negLits i)) :
    (satClauseMINLP posLits negLits).IsReflectionSymmetry γ := by
  obtain ⟨π', hπ'⟩ := hclause
  have hy_perm (x : Fin n → ℝ) (j : Fin n) :
      reflAction (satClauseMINLP posLits negLits).center γ x (γ.perm j) =
        if γ.sign j then 1 - x j else x j := by
    rw [reflAction_apply_perm, satClauseMINLP_center]; cases γ.sign j <;> simp; ring
  have hsum_eq (x : Fin n → ℝ) (i : Fin m) :
      (∑ k ∈ posLits (π' i), reflAction (satClauseMINLP posLits negLits).center γ x k) +
          (∑ k ∈ negLits (π' i), (1 - reflAction (satClauseMINLP posLits negLits).center γ x k)) =
        (∑ j ∈ posLits i, x j) + ∑ j ∈ negLits i, (1 - x j) := by
    have hm (S : Finset (Fin n)) (f : Fin n → ℝ) :
        ∑ k ∈ S, f k = ∑ k : Fin n, if k ∈ S then f k else 0 := by simp
    rw [hm (posLits (π' i)), hm (negLits (π' i)), hm (posLits i), hm (negLits i),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Equiv.sum_comp γ.perm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hy_perm x j, (hπ' i j).1, (hπ' i j).2]
    cases γ.sign j <;> simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
  have hflip (b : Bool) {t : ℝ} (ht : t = 0 ∨ t = 1) :
      (if b then 1 - t else t) = 0 ∨ (if b then 1 - t else t) = 1 := by
    cases b <;> rcases ht with rfl | rfl <;> norm_num
  rw [MINLP.isReflectionSymmetry_iff, MINLP.isGeneralSymmetry_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ by simp [MINLP.obj_def, satClauseMINLP]⟩
  rw [satClauseMINLP_isFeasible_iff, satClauseMINLP_isFeasible_iff]
  refine and_congr ⟨fun hc i ↦ hsum_eq x i ▸ hc (π' i), fun hc k ↦ ?_⟩
    ⟨fun hb j ↦ ?_, fun hb k ↦ ?_⟩
  · have hk := hc (π'⁻¹ k); have hinv : π' (π'⁻¹ k) = k := π'.apply_symm_apply k
    rwa [← hsum_eq x (π'⁻¹ k), hinv] at hk
  · have hj := hflip (γ.sign j) (hy_perm x j ▸ hb (γ.perm j))
    cases hs : γ.sign j <;> simpa [hs] using hj
  · rw [← γ.perm.apply_symm_apply k, hy_perm]; exact hflip _ (hb (γ.perm⁻¹ k))

/-! ## Shifted Linear Example and Exact Reflection-Symmetry Group (Section 4.1, Equation (4)) -/

/-- Four-variable shifted linear feasibility program
`min { 0 : 4 x_1 - 4 x_2 + x_3 - x_4 ≤ 0, x_1, x_2 ∈ [-1, 1], x_3 ∈ [1, 3], x_4 ∈ [-2, 0] }`. -/
def sdgExampleMINLP : MINLP 4 1 :=
  ⟨fun _ ↦ 0, fun _ x ↦ 4 * x 0 - 4 * x 1 + x 2 - x 3,
    ![((-1 : ℝ) : WithBot ℝ), (-1 : ℝ), (1 : ℝ), (-2 : ℝ)],
    ![((1 : ℝ) : WithTop ℝ), (1 : ℝ), (3 : ℝ), (0 : ℝ)], ∅⟩

/-- Reflection center vector of `sdgExampleMINLP`, equal to `(0, 0, 2, -1)`. -/
theorem sdgExampleMINLP_center : sdgExampleMINLP.center = ![0, 0, 2, -1] := by
  have h0 := sdgExampleMINLP.center_coe_coe (i := 0) (a := -1) (b := 1) rfl rfl
  have h1 := sdgExampleMINLP.center_coe_coe (i := Fin.succ 0) (a := -1) (b := 1) rfl rfl
  have h2 := sdgExampleMINLP.center_coe_coe (i := (Fin.succ 0).succ) (a := 1) (b := 3) rfl rfl
  have h3 := sdgExampleMINLP.center_coe_coe (i := (Fin.succ 0).succ.succ) (a := -2) (b := 0) rfl rfl
  funext i; revert i
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨by linarith, by linarith, by linarith, by linarith, trivial⟩

/-- Signed permutation `γ_1 = (1, -2)(2, -1)` of `sdgExampleMINLP`. -/
def sdgSym1 : SignedPerm 4 := ⟨Equiv.swap 0 1, fun i ↦ i == 0 || i == 1⟩
/-- Signed permutation `γ_2 = (3, -4)(4, -3)` of `sdgExampleMINLP`. -/
def sdgSym2 : SignedPerm 4 := ⟨Equiv.swap 2 3, fun i ↦ i == 2 || i == 3⟩
/-- Composite signed permutation `γ_3 = γ_2 * γ_1` of `sdgExampleMINLP`. -/
def sdgSym3 : SignedPerm 4 := sdgSym2 * sdgSym1
private def sdgCoeff : Fin 4 → ℝ := ![4, -4, 1, -1]

private lemma sdgExampleMINLP_isFeasible_iff_shifted (u : Fin 4 → ℝ) :
    sdgExampleMINLP.IsFeasible (fun i ↦ sdgExampleMINLP.center i + u i) ↔
      (∑ i : Fin 4, sdgCoeff i * u i ≤ -3) ∧ ∀ i : Fin 4, -1 ≤ u i ∧ u i ≤ 1 := by
  rw [MINLP.isFeasible_iff, sdgExampleMINLP_center, Fin.sum_univ_four]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, sdgExampleMINLP, sdgCoeff,
    Matrix.cons_val_zero, Matrix.cons_val_succ, WithBot.coe_le_coe, WithTop.coe_le_coe,
    Set.mem_empty_iff_false, implies_true, and_true]
  norm_num; constructor <;> rintro ⟨hs, h0, h1, h2, h3⟩ <;>
    exact ⟨by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma sdgExampleMINLP_reflAction_shifted_iff (γ : SignedPerm 4) (u : Fin 4 → ℝ) :
    sdgExampleMINLP.IsFeasible
      (reflAction sdgExampleMINLP.center γ (fun i ↦ sdgExampleMINLP.center i + u i)) ↔
      (∑ j : Fin 4, (sdgCoeff (γ.perm j) * (if γ.sign j then (-1 : ℝ) else 1)) * u j ≤ -3) ∧
        ∀ i : Fin 4, -1 ≤ u i ∧ u i ≤ 1 := by
  let u' : Fin 4 → ℝ := fun i ↦ (if γ⁻¹.sign i then (-1 : ℝ) else 1) * u (γ⁻¹.perm i)
  rw [show reflAction sdgExampleMINLP.center γ (fun i ↦ sdgExampleMINLP.center i + u i) =
      fun i ↦ sdgExampleMINLP.center i + u' i from funext fun i ↦ by simp [u'],
    sdgExampleMINLP_isFeasible_iff_shifted]
  have hsum : (∑ i : Fin 4, sdgCoeff i * u' i) =
      ∑ j : Fin 4, (sdgCoeff (γ.perm j) * (if γ.sign j then (-1 : ℝ) else 1)) * u j := by
    rw [show (∑ i : Fin 4, sdgCoeff i * u' i) =
        ∑ i : Fin 4, sdgCoeff i * (if γ⁻¹.sign i then (-1 : ℝ) else 1) * u (γ⁻¹.perm i) from
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [u']; ring, ← Equiv.sum_comp γ.perm
        (fun i ↦ sdgCoeff i * (if γ⁻¹.sign i then (-1 : ℝ) else 1) * u (γ⁻¹.perm i))]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hpm (b : Bool) {t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) :
      -1 ≤ (if b then (-1 : ℝ) else 1) * t ∧ (if b then (-1 : ℝ) else 1) * t ≤ 1 := by
    cases b <;> exact ⟨by simp; linarith, by simp; linarith⟩
  have hbox : (∀ i : Fin 4, -1 ≤ u' i ∧ u' i ≤ 1) ↔ (∀ i : Fin 4, -1 ≤ u i ∧ u i ≤ 1) :=
    ⟨fun h j ↦ by
      have hj := hpm (γ.sign j) (h (γ.perm j))
      simp only [u', SignedPerm.inv_sign, SignedPerm.inv_perm, Equiv.Perm.coe_inv,
        Equiv.symm_apply_apply] at hj; cases hs : γ.sign j <;> simpa [hs] using hj,
    fun h i ↦ hpm (γ⁻¹.sign i) (h (γ⁻¹.perm i))⟩
  rw [hsum, hbox]

private lemma sdg_isReflectionSymmetry_of_coeff_eq {γ : SignedPerm 4}
    (hc : ∀ j : Fin 4, sdgCoeff (γ.perm j) * (if γ.sign j then (-1 : ℝ) else 1) = sdgCoeff j) :
    sdgExampleMINLP.IsReflectionSymmetry γ := by
  rw [MINLP.isReflectionSymmetry_iff, MINLP.isGeneralSymmetry_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ by simp [MINLP.obj_def, sdgExampleMINLP]⟩
  rw [show x = fun i ↦ sdgExampleMINLP.center i + (x i - sdgExampleMINLP.center i) from
    funext fun i ↦ by ring, sdgExampleMINLP_reflAction_shifted_iff,
    sdgExampleMINLP_isFeasible_iff_shifted]; simp_rw [hc]

private lemma sdg_coeff_eq_of_isReflectionSymmetry {γ : SignedPerm 4}
    (hsym : sdgExampleMINLP.IsReflectionSymmetry γ) :
    ∀ j : Fin 4, sdgCoeff (γ.perm j) * (if γ.sign j then (-1 : ℝ) else 1) = sdgCoeff j := by
  let w (j : Fin 4) : ℝ := sdgCoeff (γ.perm j) * (if γ.sign j then (-1 : ℝ) else 1)
  have hiff (u : Fin 4 → ℝ) (hu : ∀ i, -1 ≤ u i ∧ u i ≤ 1) :
      w 0 * u 0 + w 1 * u 1 + w 2 * u 2 + w 3 * u 3 ≤ -3 ↔
        4 * u 0 - 4 * u 1 + u 2 - u 3 ≤ -3 := by
    have hfe := (MINLP.isGeneralSymmetry_iff _ _).mp
      ((MINLP.isReflectionSymmetry_iff _ _).mp hsym) |>.1 (fun i ↦ sdgExampleMINLP.center i + u i)
    rw [sdgExampleMINLP_reflAction_shifted_iff, sdgExampleMINLP_isFeasible_iff_shifted] at hfe
    have hl : (∑ j : Fin 4, (sdgCoeff (γ.perm j) * (if γ.sign j then (-1 : ℝ) else 1)) * u j) =
        w 0 * u 0 + w 1 * u 1 + w 2 * u 2 + w 3 * u 3 := Fin.sum_univ_four _
    have hr : (∑ i : Fin 4, sdgCoeff i * u i) = 4 * u 0 - 4 * u 1 + u 2 - u 3 := by
      rw [Fin.sum_univ_four]; simp only [sdgCoeff]; norm_num; ring
    rw [hl, hr] at hfe; simpa [hu] using hfe
  have h1 := (hiff ![-1, 0, 1, 1] (by simp [Fin.forall_fin_succ])).mpr (by norm_num)
  have h2 := (hiff ![-1, 0, -1, -1] (by simp [Fin.forall_fin_succ])).mpr (by norm_num)
  have h3 := (hiff ![0, 1, 1, 1] (by simp [Fin.forall_fin_succ])).mpr (by norm_num)
  have h4 := (hiff ![0, 1, -1, -1] (by simp [Fin.forall_fin_succ])).mpr (by norm_num)
  have h5 := (hiff ![-1 / 2, 0, -1, 0] (by simp [Fin.forall_fin_succ]; norm_num)).mpr (by norm_num)
  have h6 := mt (hiff ![0, 0, -1, 0] (by simp [Fin.forall_fin_succ])).mp (by norm_num)
  have h7 := (hiff ![-1 / 2, 0, 0, 1] (by simp [Fin.forall_fin_succ]; norm_num)).mpr (by norm_num)
  have h8 := mt (hiff ![0, 0, 0, 1] (by simp [Fin.forall_fin_succ])).mp (by norm_num)
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8
  have hw (j : Fin 4) : w j = 4 ∨ w j = -4 ∨ w j = 1 ∨ w j = -1 := by
    dsimp only [w]
    have hk : ∀ k : Fin 4, sdgCoeff k = 4 ∨ sdgCoeff k = -4 ∨ sdgCoeff k = 1 ∨ sdgCoeff k = -1 := by
      simp [Fin.forall_fin_succ, sdgCoeff]
    rcases hk (γ.perm j) with h | h | h | h <;> cases γ.sign j <;> simp [h]
  have hw0 : w 0 = 4 := by rcases hw 0 with h | h | h | h <;> linarith
  have hw1 : w 1 = -4 := by rcases hw 1 with h | h | h | h <;> linarith
  have hw2 : w 2 = 1 := by rcases hw 2 with h | h | h | h <;> linarith
  have hw3 : w 3 = -1 := by rcases hw 3 with h | h | h | h <;> linarith
  change ∀ j : Fin 4, w j = sdgCoeff j
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, sdgCoeff, Matrix.cons_val_zero,
    Matrix.cons_val_succ]; exact ⟨hw0, hw1, hw2, hw3, trivial⟩

/-- Complete classification of the reflection symmetries of `sdgExampleMINLP`:
`γ : SignedPerm 4` is a reflection symmetry iff `γ ∈ {1, sdgSym1, sdgSym2, sdgSym3}`. -/
theorem sdgExampleMINLP_isReflectionSymmetry_iff (γ : SignedPerm 4) :
    sdgExampleMINLP.IsReflectionSymmetry γ ↔
      γ = 1 ∨ γ = sdgSym1 ∨ γ = sdgSym2 ∨ γ = sdgSym3 := by
  constructor
  · intro hsym
    let cZ : Fin 4 → ℤ := ![4, -4, 1, -1]
    have hcZ (j : Fin 4) : cZ (γ.perm j) * (if γ.sign j then (-1 : ℤ) else 1) = cZ j := by
      have hj := sdg_coeff_eq_of_isReflectionSymmetry hsym j
      have hcast (k : Fin 4) : sdgCoeff k = (cZ k : ℝ) := by fin_cases k <;> simp [sdgCoeff, cZ]
      rw [hcast, hcast, show (if γ.sign j then (-1 : ℝ) else 1) =
        ((if γ.sign j then (-1 : ℤ) else 1 : ℤ) : ℝ) by cases γ.sign j <;> simp] at hj
      exact_mod_cast hj
    have h01 : ∀ (p0 p1 : Fin 4) (s0 s1 : Bool), p0 ≠ p1 → cZ p0 * (if s0 then -1 else 1) = 4 →
        cZ p1 * (if s1 then -1 else 1) = -4 → (p0 = 0 ∧ p1 = 1 ∧ s0 = false ∧ s1 = false) ∨
          (p0 = 1 ∧ p1 = 0 ∧ s0 = true ∧ s1 = true) := by decide
    have h23 : ∀ (p2 p3 : Fin 4) (s2 s3 : Bool), p2 ≠ p3 → cZ p2 * (if s2 then -1 else 1) = 1 →
        cZ p3 * (if s3 then -1 else 1) = -1 → (p2 = 2 ∧ p3 = 3 ∧ s2 = false ∧ s3 = false) ∨
          (p2 = 3 ∧ p3 = 2 ∧ s2 = true ∧ s3 = true) := by decide
    have heq (δ : SignedPerm 4) (h : δ.perm 0 = γ.perm 0 ∧ δ.perm 1 = γ.perm 1 ∧
        δ.perm 2 = γ.perm 2 ∧ δ.perm 3 = γ.perm 3 ∧ δ.sign 0 = γ.sign 0 ∧ δ.sign 1 = γ.sign 1 ∧
        δ.sign 2 = γ.sign 2 ∧ δ.sign 3 = γ.sign 3) : γ = δ :=
      SignedPerm.ext (Equiv.Perm.ext fun i ↦ by fin_cases i <;> simp [h])
        (funext fun i ↦ by fin_cases i <;> simp [h])
    rcases h01 _ _ _ _ (γ.perm.injective.ne (by decide)) (hcZ 0) (hcZ 1) with
        ⟨p0, p1, s0, s1⟩ | ⟨p0, p1, s0, s1⟩ <;>
      rcases h23 _ _ _ _ (γ.perm.injective.ne (by decide)) (hcZ 2) (hcZ 3) with
        ⟨p2, p3, s2, s3⟩ | ⟨p2, p3, s2, s3⟩
    · exact Or.inl (heq 1 (by rw [p0, p1, p2, p3, s0, s1, s2, s3]; decide))
    · exact Or.inr (Or.inr (Or.inl (heq sdgSym2 (by rw [p0, p1, p2, p3, s0, s1, s2, s3]; decide))))
    · exact Or.inr (Or.inl (heq sdgSym1 (by rw [p0, p1, p2, p3, s0, s1, s2, s3]; decide)))
    · exact Or.inr (Or.inr (Or.inr (heq sdgSym3 (by rw [p0, p1, p2, p3, s0, s1, s2, s3]; decide))))
  · rintro (rfl | rfl | rfl | rfl) <;> apply sdg_isReflectionSymmetry_of_coeff_eq <;>
      simp [Fin.forall_fin_succ, sdgSym1, sdgSym2, sdgSym3, sdgCoeff, Equiv.swap_apply_def]

end Papers.arxiv_2405_08379
