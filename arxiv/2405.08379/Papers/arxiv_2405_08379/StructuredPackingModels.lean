module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher Hojny, "Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming", arXiv:2405.08379, https://arxiv.org/abs/2405.08379. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.EquivFin
public import Papers.arxiv_2405_08379.ColumnReflections
public import Papers.arxiv_2405_08379.Defs
public import Papers.arxiv_2405_08379.MatrixSymmetries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix-Variable MINLP Models: Geometric Packing, Kissing Numbers, and Symmetry Settings

This module formalizes the flattened matrix-plus-scalar `MINLP` variable bridge, the `ℓ₁`-ball
geometric packing and kissing number formulations, their row-permutation, column-permutation, and
column-reflection symmetries, orbit normal-form theorems, and the `sym1`–`sym6` symmetry-handling
hierarchy from Section 7.2 of Christopher Hojny, *"Detecting and Handling Reflection Symmetries in
Mixed-Integer (Nonlinear) Programming"*
(`preprint_reflection_symmetries.tex`, `arXiv:2405.08379v1`)
under standard Lean axioms.

## Main declarations

- **Matrix bridge**: `matIdx`, `auxIdx`, `vecToMat`, `vecAux`, `forall_mat_bounds_iff`,
  `matRowSignedPerm`, `matColSignedPerm`, `matColReflSignedPerm`, `reflAction_matRowSignedPerm`,
  `reflAction_matColSignedPerm`, `reflAction_matColReflSignedPerm`, `exists_orbit_colReflHandling`.
- **Geometric packing & kissing numbers**: `geomPackingMINLP`, `geomPackingMINLP_obj`,
  `geomPackingMINLP_center_matIdx`, `geomPackingMINLP_isFeasible_iff`,
  `geomPacking_isReflectionSymmetry_{rowPerm,colPerm,colRefl}`,
  `geomPacking_exists_orbit_{colReflHandling,sorted_firstRow_nonneg}`, `kissingNumberMINLP`,
  `kissing_sqDist_eq`, `kissingNumberMINLP_isFeasible_iff`,
  `kissingNumber_isReflectionSymmetry_{rowPerm,colPerm,colRefl}`,
  `kissingNumber_exists_orbit_colReflHandling`.
- **Symmetry hierarchy `sym1`–`sym6`**: `SymSetting1`..`SymSetting6`,
  `symSetting3_to_symSetting2`, `symSetting2_to_symSetting1`,
  `satisfiesColReflHandling_to_symSetting5`, `symSetting5_to_symSetting4`,
  `exists_rowPerm_colPerm_colRefl_symSetting3`, `not_exists_symSetting6_counterexampleMat3`.

## Source correspondence & errata

Corresponds to `preprint_reflection_symmetries.tex`
(`arXiv:2405.08379v1`), Section 6, Section 6.3 Proposition 6.1, and Section 7.2
(`\label{sec:numericsApplications}`, lines 3042–3089
and 3221–3238). In lines 3229–3231 (`arXiv:2405.08379v1`), `sym5` writes
`M_{n_j + 1, 1} ≥ M_{n_j + 2} ≥ ... ≥ M_{n_{j-1}, 1}` for `j ∈ [q] ∪ {0}` (omitting `,1` on
`M_{n_j + 2}` and inheriting `j = 0` from Proposition 6.1), and `sym6` combines `sym1` with `sym5`:
`not_exists_symSetting6_counterexampleMat3` refutes `SymSetting6` on `counterexampleMat3`, whereas
`exists_rowPerm_colPerm_colRefl_symSetting3` establishes universal validity of `SymSetting3`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08379

open scoped Matrix

section SymmetryHelpers

/-- Sufficient criterion for `P.IsPermSymmetry π` from forward feasibility of `π` and `π⁻¹`
together with objective invariance. -/
theorem isPermSymmetry_of_forward {n m : ℕ} {P : MINLP n m} {π : Equiv.Perm (Fin n)}
    (hfwd : ∀ x, P.IsFeasible x → P.IsFeasible (permAction π x))
    (hbwd : ∀ x, P.IsFeasible x → P.IsFeasible (permAction π⁻¹ x))
    (hobj : ∀ x, P.obj (permAction π x) = P.obj x) : P.IsPermSymmetry π := by
  rw [MINLP.isPermSymmetry_iff, MINLP.isGeneralSymmetry_iff]
  refine ⟨fun x ↦ ⟨fun h ↦ ?_, hfwd x⟩, hobj⟩
  have h' := hbwd (permAction π x) h; rwa [permAction_inv_left] at h'

/-- Sufficient criterion for `P.IsReflectionSymmetry γ` from forward feasibility of `γ` and `γ⁻¹`
together with objective invariance. -/
theorem isReflectionSymmetry_of_forward {n m : ℕ} {P : MINLP n m} {γ : SignedPerm n}
    (hfwd : ∀ x, P.IsFeasible x → P.IsFeasible (reflAction P.center γ x))
    (hbwd : ∀ x, P.IsFeasible x → P.IsFeasible (reflAction P.center γ⁻¹ x))
    (hobj : ∀ x, P.obj (reflAction P.center γ x) = P.obj x) : P.IsReflectionSymmetry γ := by
  rw [MINLP.isReflectionSymmetry_iff, MINLP.isGeneralSymmetry_iff]
  refine ⟨fun x ↦ ⟨fun h ↦ ?_, hfwd x⟩, hobj⟩
  have h' := hbwd (reflAction P.center γ x) h; rwa [reflAction_inv_left] at h'

/-- Sufficient criterion for `P.IsReflectionSymmetry γ` when `γ⁻¹ = γ`. -/
theorem isReflectionSymmetry_of_involutive {n m : ℕ} {P : MINLP n m} {γ : SignedPerm n}
    (hinv : γ⁻¹ = γ) (hfwd : ∀ x, P.IsFeasible x → P.IsFeasible (reflAction P.center γ x))
    (hobj : ∀ x, P.obj (reflAction P.center γ x) = P.obj x) : P.IsReflectionSymmetry γ :=
  isReflectionSymmetry_of_forward hfwd (by rw [hinv]; exact hfwd) hobj

/-- Evaluation of `P.obj x` when `P.c` is supported on a single coordinate `k₀` with weight `a`. -/
theorem single_coord_obj {n m : ℕ} (P : MINLP n m) (k₀ : Fin n) (a : ℝ)
    (hc : ∀ k, P.c k = if k = k₀ then a else 0) (x : Fin n → ℝ) : P.obj x = a * x k₀ := by
  rw [MINLP.obj_def]
  have hterm : ∀ k : Fin n, P.c k * x k = if k = k₀ then a * x k else 0 := fun k ↦ by
    rw [hc k]; split_ifs <;> simp
  simp [hterm]

private theorem forall_lt_perm_imp {n : ℕ} {R : Fin n → Fin n → Prop}
    (hsym : ∀ s t, R s t → R t s) (π : Equiv.Perm (Fin n))
    (h : ∀ s t : Fin n, s < t → R s t) : ∀ s t : Fin n, s < t → R (π s) (π t) := by
  intro s t hst
  rcases lt_trichotomy (π s) (π t) with hlt | heq | hgt
  · exact h (π s) (π t) hlt
  · exact absurd (π.injective heq) (ne_of_lt hst)
  · exact hsym (π t) (π s) (h (π t) (π s) hgt)

end SymmetryHelpers

section MatrixVariableBridge

/-- Variable index of matrix entry `(s, i)` in `Fin (n * d + 1)`. -/
def matIdx (n d : ℕ) (s : Fin n) (i : Fin d) : Fin (n * d + 1) :=
  (finProdFinEquiv (s, i)).castSucc

lemma matIdx_def (n d : ℕ) (s : Fin n) (i : Fin d) :
    matIdx n d s i = (finProdFinEquiv (s, i)).castSucc := rfl
@[simp] lemma matIdx_val_lt (n d : ℕ) (s : Fin n) (i : Fin d) :
    (matIdx n d s i).val < n * d := (finProdFinEquiv (s, i)).isLt

/-- Variable index of the auxiliary scalar variable (`r` or `α`) in `Fin (n * d + 1)`. -/
def auxIdx (n d : ℕ) : Fin (n * d + 1) := Fin.last (n * d)

lemma auxIdx_def (n d : ℕ) : auxIdx n d = Fin.last (n * d) := rfl
@[simp, grind =] lemma auxIdx_val (n d : ℕ) : (auxIdx n d).val = n * d := rfl

/-- Extracts the `n × d` variable matrix from a flattened vector `v : Fin (n * d + 1) → ℝ`. -/
def vecToMat {n d : ℕ} (v : Fin (n * d + 1) → ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun s i ↦ v (matIdx n d s i)

lemma vecToMat_def {n d : ℕ} (v : Fin (n * d + 1) → ℝ) :
    vecToMat v = Matrix.of fun s i ↦ v (matIdx n d s i) := rfl

/-- Extracts the auxiliary scalar variable (`r` or `α`) from `v : Fin (n * d + 1) → ℝ`. -/
def vecAux {n d : ℕ} (v : Fin (n * d + 1) → ℝ) : ℝ := v (auxIdx n d)

lemma vecAux_def {n d : ℕ} (v : Fin (n * d + 1) → ℝ) : vecAux v = v (auxIdx n d) := rfl

@[simp, grind =] lemma vecToMat_apply {n d : ℕ} (v : Fin (n * d + 1) → ℝ) (s : Fin n) (i : Fin d) :
    vecToMat v s i = v (matIdx n d s i) := rfl
@[simp, grind =] lemma vecAux_apply {n d : ℕ} (v : Fin (n * d + 1) → ℝ) :
    vecAux v = v (auxIdx n d) := rfl

/-- Canonical equivalence splitting `Fin (n * d + 1)` into `(Fin n × Fin d) ⊕ Unit`. -/
def matPlusAuxEquiv (n d : ℕ) : Fin (n * d + 1) ≃ (Fin n × Fin d) ⊕ Unit :=
  (finSumFinEquiv.symm : Fin (n * d + 1) ≃ Fin (n * d) ⊕ Fin 1).trans
    (Equiv.sumCongr finProdFinEquiv.symm (Equiv.equivPUnit.{1} (Fin 1)))

/-- Signed permutation on `Fin (n * d + 1)` permuting matrix rows by `π` and fixing `auxIdx`. -/
def matRowSignedPerm (n d : ℕ) (π : Equiv.Perm (Fin n)) : SignedPerm (n * d + 1) :=
  signedPermOfPerm <| (matPlusAuxEquiv n d).permCongr.symm
    (Equiv.Perm.sumCongr (Equiv.prodCongr π (Equiv.refl _)) (Equiv.refl _))

/-- Signed permutation on `Fin (n * d + 1)` permuting matrix columns by `σ` and fixing `auxIdx`. -/
def matColSignedPerm (n d : ℕ) (σ : Equiv.Perm (Fin d)) : SignedPerm (n * d + 1) :=
  signedPermOfPerm <| (matPlusAuxEquiv n d).permCongr.symm
    (Equiv.Perm.sumCongr (Equiv.prodCongr (Equiv.refl _) σ) (Equiv.refl _))

/-- Signed permutation on `Fin (n * d + 1)` reflecting matrix columns selected by `mask` and fixing
`auxIdx`. -/
def matColReflSignedPerm (n d : ℕ) (mask : Fin d → Bool) : SignedPerm (n * d + 1) where
  perm := 1
  sign k := if h : k.val < n * d then mask (finProdFinEquiv.symm ⟨k.val, h⟩).2 else false

private lemma matPlusAuxEquiv_matIdx (n d : ℕ) (s : Fin n) (i : Fin d) :
    matPlusAuxEquiv n d (matIdx n d s i) = Sum.inl (s, i) := by
  simp only [matPlusAuxEquiv, matIdx, Equiv.trans_apply]
  have hcast : (finProdFinEquiv (s, i)).castSucc =
      finSumFinEquiv (Sum.inl (finProdFinEquiv (s, i))) := by ext; simp [Fin.val_castSucc]
  rw [hcast, Equiv.symm_apply_apply]; simp

private lemma matPlusAuxEquiv_auxIdx (n d : ℕ) :
    matPlusAuxEquiv n d (auxIdx n d) = Sum.inr () := by
  simp only [matPlusAuxEquiv, auxIdx, Equiv.trans_apply]
  have hlast : (Fin.last (n * d) : Fin (n * d + 1)) = finSumFinEquiv (Sum.inr 0) := by ext; simp
  rw [hlast, Equiv.symm_apply_apply]; rfl

private lemma matPlusAuxEquiv_symm_inl (n d : ℕ) (s : Fin n) (i : Fin d) :
    (matPlusAuxEquiv n d).symm (Sum.inl (s, i)) = matIdx n d s i :=
  (matPlusAuxEquiv n d).injective (by rw [Equiv.apply_symm_apply, matPlusAuxEquiv_matIdx])

private lemma matPlusAuxEquiv_symm_inr (n d : ℕ) :
    (matPlusAuxEquiv n d).symm (Sum.inr ()) = auxIdx n d :=
  (matPlusAuxEquiv n d).injective (by rw [Equiv.apply_symm_apply, matPlusAuxEquiv_auxIdx])

/-- Group-inverse law for `matRowSignedPerm`. -/
@[simp, grind =] theorem matRowSignedPerm_inv (n d : ℕ) (π : Equiv.Perm (Fin n)) :
    (matRowSignedPerm n d π)⁻¹ = matRowSignedPerm n d π⁻¹ := by
  ext k <;> simp [matRowSignedPerm, Equiv.permCongr_def]

/-- Group-inverse law for `matColSignedPerm`. -/
@[simp, grind =] theorem matColSignedPerm_inv (n d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (matColSignedPerm n d σ)⁻¹ = matColSignedPerm n d σ⁻¹ := by
  ext k <;> simp [matColSignedPerm, Equiv.permCongr_def]

/-- Involution law `(matColReflSignedPerm n d mask)⁻¹ = matColReflSignedPerm n d mask`. -/
@[simp, grind =] theorem matColReflSignedPerm_inv (n d : ℕ) (mask : Fin d → Bool) :
    (matColReflSignedPerm n d mask)⁻¹ = matColReflSignedPerm n d mask := by
  ext k <;> simp [matColReflSignedPerm]

/-- Action of `matRowSignedPerm n d π` on `vecToMat` and `vecAux` when matrix centers vanish. -/
theorem reflAction_matRowSignedPerm {n d : ℕ} {ξ : Fin (n * d + 1) → ℝ}
    (hξ : ∀ s i, ξ (matIdx n d s i) = 0) (π : Equiv.Perm (Fin n)) (v : Fin (n * d + 1) → ℝ) :
    vecToMat (reflAction ξ (matRowSignedPerm n d π) v) = rowPermAction π (vecToMat v) ∧
      vecAux (reflAction ξ (matRowSignedPerm n d π) v) = vecAux v := by
  constructor
  · ext s i
    rw [vecToMat_apply, rowPermAction_apply, reflAction_apply, matRowSignedPerm_inv]
    simp [matRowSignedPerm, matPlusAuxEquiv_matIdx, matPlusAuxEquiv_symm_inl, hξ]
  · rw [vecAux_apply, reflAction_apply, matRowSignedPerm_inv]
    simp [matRowSignedPerm, matPlusAuxEquiv_auxIdx, matPlusAuxEquiv_symm_inr]

/-- Action of `matColSignedPerm n d σ` on `vecToMat` and `vecAux` when matrix centers vanish. -/
theorem reflAction_matColSignedPerm {n d : ℕ} {ξ : Fin (n * d + 1) → ℝ}
    (hξ : ∀ s i, ξ (matIdx n d s i) = 0) (σ : Equiv.Perm (Fin d)) (v : Fin (n * d + 1) → ℝ) :
    vecToMat (reflAction ξ (matColSignedPerm n d σ) v) = colPermAction σ (vecToMat v) ∧
      vecAux (reflAction ξ (matColSignedPerm n d σ) v) = vecAux v := by
  constructor
  · ext s i
    rw [vecToMat_apply, colPermAction_apply, reflAction_apply, matColSignedPerm_inv]
    simp [matColSignedPerm, matPlusAuxEquiv_matIdx, matPlusAuxEquiv_symm_inl, hξ]
  · rw [vecAux_apply, reflAction_apply, matColSignedPerm_inv]
    simp [matColSignedPerm, matPlusAuxEquiv_auxIdx, matPlusAuxEquiv_symm_inr]

/-- Action of `matColReflSignedPerm n d mask` on `vecToMat` and `vecAux` when matrix centers
vanish. -/
theorem reflAction_matColReflSignedPerm {n d : ℕ} {ξ : Fin (n * d + 1) → ℝ}
    (hξ : ∀ s i, ξ (matIdx n d s i) = 0) (mask : Fin d → Bool) (v : Fin (n * d + 1) → ℝ) :
    vecToMat (reflAction ξ (matColReflSignedPerm n d mask) v) = colReflAction 0 mask (vecToMat v) ∧
      vecAux (reflAction ξ (matColReflSignedPerm n d mask) v) = vecAux v := by
  have hsign_mat : ∀ s i, (matColReflSignedPerm n d mask).sign (matIdx n d s i) = mask i := by
    intro s i
    simp only [matColReflSignedPerm, matIdx, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta,
      Equiv.symm_apply_apply]
  have hsign_aux : (matColReflSignedPerm n d mask).sign (auxIdx n d) = false := by
    simp [matColReflSignedPerm, auxIdx]
  constructor
  · ext s i
    rw [vecToMat_apply, colReflAction_apply, reflAction_apply, matColReflSignedPerm_inv,
      hsign_mat s i]
    simp only [Pi.zero_apply, mul_zero, zero_sub, matColReflSignedPerm, Equiv.Perm.one_apply, hξ]
    cases mask i <;> simp
  · rw [vecAux_apply, reflAction_apply, matColReflSignedPerm_inv, hsign_aux]
    simp [matColReflSignedPerm]

/-- Splitting coordinatewise box bounds on `Fin (n * d + 1)` into matrix entry bounds on `[a, b]`
and scalar bounds `[loAux, hiAux]` on `vecAux`. -/
theorem forall_mat_bounds_iff {n d : ℕ} {a b : ℝ} {loAux : WithBot ℝ} {hiAux : WithTop ℝ}
    (v : Fin (n * d + 1) → ℝ) :
    (∀ k : Fin (n * d + 1),
        (if k.val < n * d then (a : WithBot ℝ) else loAux) ≤ (v k : WithBot ℝ) ∧
        (v k : WithTop ℝ) ≤ (if k.val < n * d then (b : WithTop ℝ) else hiAux)) ↔
      (∀ s i, a ≤ vecToMat v s i ∧ vecToMat v s i ≤ b) ∧
        (loAux ≤ (vecAux v : WithBot ℝ) ∧ (vecAux v : WithTop ℝ) ≤ hiAux) := by
  constructor
  · intro h
    exact ⟨fun s i ↦ by simpa [vecToMat_apply] using h (matIdx n d s i),
      by simpa [auxIdx, vecAux_apply] using h (auxIdx n d)⟩
  · rintro ⟨hm, ha⟩ k
    by_cases hk : k.val < n * d
    · let p := finProdFinEquiv.symm ⟨k.val, hk⟩
      have hidx : matIdx n d p.1 p.2 = k :=
        Fin.ext (by simp only [matIdx, p, Prod.mk.eta, Equiv.apply_symm_apply, Fin.val_castSucc])
      have hp := hm p.1 p.2
      rw [vecToMat_apply, hidx] at hp; simpa [hk] using hp
    · have hidx : k = auxIdx n d := Fin.ext (by simp [auxIdx]; omega)
      rw [hidx]; simpa [auxIdx] using ha

/-- General orbit-reduction principle for zero-centered matrix-plus-scalar `MINLP` models admitting
all row permutations and column reflections: every feasible vector admits an objective-preserving
orbit representative satisfying `SatisfiesColReflHandling 0`. -/
theorem exists_orbit_colReflHandling {n d m : ℕ} {P : MINLP (n * d + 1) m}
    (hξ : ∀ s i, P.center (matIdx n d s i) = 0)
    (hrow : ∀ π : Equiv.Perm (Fin n), P.IsReflectionSymmetry (matRowSignedPerm n d π))
    (hrefl : ∀ mask : Fin d → Bool, P.IsReflectionSymmetry (matColReflSignedPerm n d mask))
    {v : Fin (n * d + 1) → ℝ} (hv : P.IsFeasible v) :
    ∃ γ ∈ P.reflectionSymmetryGroup,
      let v' := reflAction P.center γ v
      P.IsFeasible v' ∧ P.obj v' = P.obj v ∧ SatisfiesColReflHandling 0 (vecToMat v') := by
  obtain ⟨π, mask, hhand⟩ := prop_handlerefl (0 : Fin d → ℝ) (vecToMat v)
  let γ := matColReflSignedPerm n d mask * matRowSignedPerm n d π
  have hmem : γ ∈ P.reflectionSymmetryGroup := Subgroup.mul_mem _
    ((P.mem_reflectionSymmetryGroup_iff _).mpr (hrefl mask))
    ((P.mem_reflectionSymmetryGroup_iff _).mpr (hrow π))
  have hsym := (P.isGeneralSymmetry_iff _).mp
    ((P.isReflectionSymmetry_iff _).mp ((P.mem_reflectionSymmetryGroup_iff _).mp hmem))
  refine ⟨γ, hmem, (hsym.1 v).mpr hv, hsym.2 v, ?_⟩
  rw [reflAction_mul, (reflAction_matColReflSignedPerm hξ mask _).1,
    (reflAction_matRowSignedPerm hξ π v).1]; exact hhand

end MatrixVariableBridge

section GeometricPacking

/-- `MINLP` formulation of the `ℓ₁`-ball geometric packing problem: pack `n` non-overlapping
`d`-dimensional `ℓ₁`-balls of radius `r` into `[-1, 1]^d`, maximizing `r`. -/
def geomPackingMINLP (n d : ℕ) : MINLP (n * d + 1) (n * n + 2 * (n * d)) where
  c k := if k = auxIdx n d then -1 else 0
  g k v :=
    if hk : k.val < n * n then
      let p := finProdFinEquiv.symm ⟨k.val, hk⟩
      if p.1 < p.2 then
        2 * vecAux v - ∑ i : Fin d, |vecToMat v p.1 i - vecToMat v p.2 i|
      else 0
    else if hk1 : k.val < n * n + n * d then
      let p := finProdFinEquiv.symm ⟨k.val - n * n, by omega⟩
      (-1) + vecAux v - vecToMat v p.1 p.2
    else
      let p := finProdFinEquiv.symm ⟨k.val - (n * n + n * d), by omega⟩
      vecToMat v p.1 p.2 + vecAux v - 1
  lower k := if k.val < n * d then ((-1 : ℝ) : WithBot ℝ) else ((0 : ℝ) : WithBot ℝ)
  upper k := if k.val < n * d then ((1 : ℝ) : WithTop ℝ) else ⊤
  intVars := ∅

/-- Linear objective of `geomPackingMINLP n d` equals `-vecAux v` (minimizing `-r`). -/
@[simp, grind =] theorem geomPackingMINLP_obj (n d : ℕ) (v : Fin (n * d + 1) → ℝ) :
    (geomPackingMINLP n d).obj v = -vecAux v := by
  have h := single_coord_obj (geomPackingMINLP n d) (auxIdx n d) (-1) (fun _ ↦ rfl) v
  rw [vecAux_apply]; linarith

/-- Every matrix variable in `geomPackingMINLP n d` has domain reflection center `0`. -/
@[simp, grind =] theorem geomPackingMINLP_center_matIdx (n d : ℕ) (s : Fin n) (i : Fin d) :
    (geomPackingMINLP n d).center (matIdx n d s i) = 0 := by
  have h := (geomPackingMINLP n d).center_coe_coe (i := matIdx n d s i) (a := -1) (b := 1)
    (by simp [geomPackingMINLP]) (by simp [geomPackingMINLP])
  linarith

/-- Explicit feasibility characterization of `geomPackingMINLP n d`. -/
theorem geomPackingMINLP_isFeasible_iff (n d : ℕ) (v : Fin (n * d + 1) → ℝ) :
    (geomPackingMINLP n d).IsFeasible v ↔
      (∀ s t : Fin n, s < t → 2 * vecAux v ≤ ∑ i : Fin d, |vecToMat v s i - vecToMat v t i|) ∧
      (∀ s i, -1 + vecAux v ≤ vecToMat v s i ∧ vecToMat v s i ≤ 1 - vecAux v) ∧
      (∀ s i, -1 ≤ vecToMat v s i ∧ vecToMat v s i ≤ 1) ∧
      0 ≤ vecAux v := by
  rw [MINLP.isFeasible_iff]
  constructor
  · rintro ⟨hg, hb, _⟩
    have ⟨hbm, hba⟩ := (forall_mat_bounds_iff v).mp hb
    refine ⟨fun s t hst ↦ ?_, fun s i ↦ ⟨?_, ?_⟩, hbm, WithBot.coe_le_coe.mp hba.1⟩
    · have hp_lt := (finProdFinEquiv (s, t)).isLt
      let k : Fin (n * n + 2 * (n * d)) := ⟨(finProdFinEquiv (s, t)).val, by omega⟩
      have hk := hg k
      have hklt : k.val < n * n := hp_lt
      simp only [geomPackingMINLP, hklt, ↓reduceDIte] at hk
      have hfin : (⟨k.val, hklt⟩ : Fin (n * n)) = finProdFinEquiv (s, t) := Fin.ext rfl
      rw [hfin, finProdFinEquiv.symm_apply_apply] at hk
      simp only [hst, ↓reduceIte] at hk; linarith
    · have hp_lt := (finProdFinEquiv (s, i)).isLt
      let k : Fin (n * n + 2 * (n * d)) := ⟨n * n + (finProdFinEquiv (s, i)).val, by omega⟩
      have hk := hg k
      simp only [geomPackingMINLP, show ¬ k.val < n * n by dsimp [k]; omega,
        show k.val < n * n + n * d by dsimp [k]; omega, ↓reduceDIte] at hk
      have hfin : (⟨k.val - n * n, by dsimp [k]; omega⟩ : Fin (n * d)) = finProdFinEquiv (s, i) :=
        Fin.ext (by simp [k])
      rw [hfin, finProdFinEquiv.symm_apply_apply] at hk; linarith
    · have hp_lt := (finProdFinEquiv (s, i)).isLt
      let k : Fin (n * n + 2 * (n * d)) :=
        ⟨n * n + n * d + (finProdFinEquiv (s, i)).val, by omega⟩
      have hk := hg k
      simp only [geomPackingMINLP, show ¬ k.val < n * n by dsimp [k]; omega,
        show ¬ k.val < n * n + n * d by dsimp [k]; omega, ↓reduceDIte] at hk
      have hfin :
          (⟨k.val - (n * n + n * d), by dsimp [k]; omega⟩ : Fin (n * d)) = finProdFinEquiv (s, i) :=
        Fin.ext (by simp [k])
      rw [hfin, finProdFinEquiv.symm_apply_apply] at hk; linarith
  · rintro ⟨hpair, hbox, hbm, hr⟩
    refine ⟨fun k ↦ ?_, (forall_mat_bounds_iff v).mpr ⟨hbm, WithBot.coe_le_coe.mpr hr, le_top⟩,
      fun _ h ↦ h.elim⟩
    simp only [geomPackingMINLP]
    split_ifs with hk0 hlt hk1
    · linarith [hpair _ _ hlt]
    · exact le_rfl
    · let p : Fin n × Fin d := finProdFinEquiv.symm ⟨k.val - n * n, by omega⟩
      linarith [(hbox p.1 p.2).1]
    · let p : Fin n × Fin d := finProdFinEquiv.symm ⟨k.val - (n * n + n * d), by omega⟩
      linarith [(hbox p.1 p.2).2]

private lemma geomPacking_rowPerm_fwd (n d : ℕ) (π : Equiv.Perm (Fin n)) (v : Fin (n * d + 1) → ℝ)
    (hv : (geomPackingMINLP n d).IsFeasible v) :
    (geomPackingMINLP n d).IsFeasible
      (reflAction (geomPackingMINLP n d).center (matRowSignedPerm n d π) v) := by
  obtain ⟨hm, ha⟩ := reflAction_matRowSignedPerm (geomPackingMINLP_center_matIdx n d) π v
  rw [geomPackingMINLP_isFeasible_iff] at hv ⊢
  obtain ⟨hpair, hbox, hbm, hr⟩ := hv
  rw [hm, ha]; simp only [rowPermAction_apply]
  refine ⟨forall_lt_perm_imp (fun s t hst ↦ ?_) π⁻¹ hpair, fun s i ↦ hbox (π⁻¹ s) i,
    fun s i ↦ hbm (π⁻¹ s) i, hr⟩
  have hsum : (∑ i : Fin d, |vecToMat v t i - vecToMat v s i|) =
      ∑ i : Fin d, |vecToMat v s i - vecToMat v t i| :=
    Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
  linarith

/-- Every row (ball) permutation is a reflection symmetry of `geomPackingMINLP`. -/
theorem geomPacking_isReflectionSymmetry_rowPerm (n d : ℕ) (π : Equiv.Perm (Fin n)) :
    (geomPackingMINLP n d).IsReflectionSymmetry (matRowSignedPerm n d π) :=
  isReflectionSymmetry_of_forward (geomPacking_rowPerm_fwd n d π)
    (matRowSignedPerm_inv n d π ▸ geomPacking_rowPerm_fwd n d π⁻¹) fun v ↦ by
      rw [geomPackingMINLP_obj, geomPackingMINLP_obj,
        (reflAction_matRowSignedPerm (geomPackingMINLP_center_matIdx n d) π v).2]

private lemma geomPacking_colPerm_fwd (n d : ℕ) (σ : Equiv.Perm (Fin d)) (v : Fin (n * d + 1) → ℝ)
    (hv : (geomPackingMINLP n d).IsFeasible v) :
    (geomPackingMINLP n d).IsFeasible
      (reflAction (geomPackingMINLP n d).center (matColSignedPerm n d σ) v) := by
  obtain ⟨hm, ha⟩ := reflAction_matColSignedPerm (geomPackingMINLP_center_matIdx n d) σ v
  rw [geomPackingMINLP_isFeasible_iff] at hv ⊢
  obtain ⟨hpair, hbox, hbm, hr⟩ := hv
  rw [hm, ha]; simp only [colPermAction_apply]
  refine ⟨fun s t hst ↦ ?_, fun s i ↦ hbox s (σ⁻¹ i), fun s i ↦ hbm s (σ⁻¹ i), hr⟩
  rw [Equiv.sum_comp σ⁻¹ (fun i ↦ |vecToMat v s i - vecToMat v t i|)]; exact hpair s t hst

/-- Every column (coordinate) permutation is a reflection symmetry of `geomPackingMINLP`. -/
theorem geomPacking_isReflectionSymmetry_colPerm (n d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (geomPackingMINLP n d).IsReflectionSymmetry (matColSignedPerm n d σ) :=
  isReflectionSymmetry_of_forward (geomPacking_colPerm_fwd n d σ)
    (matColSignedPerm_inv n d σ ▸ geomPacking_colPerm_fwd n d σ⁻¹) fun v ↦ by
      rw [geomPackingMINLP_obj, geomPackingMINLP_obj,
        (reflAction_matColSignedPerm (geomPackingMINLP_center_matIdx n d) σ v).2]

/-- Every column reflection bitmask (including individual column reflections) is a reflection
symmetry of `geomPackingMINLP`. -/
theorem geomPacking_isReflectionSymmetry_colRefl (n d : ℕ) (mask : Fin d → Bool) :
    (geomPackingMINLP n d).IsReflectionSymmetry (matColReflSignedPerm n d mask) := by
  refine isReflectionSymmetry_of_involutive (matColReflSignedPerm_inv n d mask) (fun v hv ↦ ?_)
    fun v ↦ by rw [geomPackingMINLP_obj, geomPackingMINLP_obj,
      (reflAction_matColReflSignedPerm (geomPackingMINLP_center_matIdx n d) mask v).2]
  obtain ⟨hm, ha⟩ := reflAction_matColReflSignedPerm (geomPackingMINLP_center_matIdx n d) mask v
  rw [geomPackingMINLP_isFeasible_iff] at hv ⊢
  obtain ⟨hpair, hbox, hbm, hr⟩ := hv
  rw [hm, ha]; refine ⟨fun s t hst ↦ ?_, fun s i ↦ ?_, fun s i ↦ ?_, hr⟩
  · rw [show (∑ i : Fin d,
        |colReflAction 0 mask (vecToMat v) s i - colReflAction 0 mask (vecToMat v) t i|) =
      ∑ i : Fin d, |vecToMat v s i - vecToMat v t i| from Finset.sum_congr rfl fun i _ ↦ by
        simp only [colReflAction_apply, Pi.zero_apply, mul_zero, zero_sub]
        cases mask i
        · simp
        · simp only [↓reduceIte, sub_neg_eq_add]
          rw [show -vecToMat v s i + vecToMat v t i = -(vecToMat v s i - vecToMat v t i) by ring,
            abs_neg]]
    exact hpair s t hst
  · simp only [colReflAction_apply, Pi.zero_apply, mul_zero, zero_sub]
    cases mask i
    · simpa using hbox s i
    · simp only [↓reduceIte]; exact ⟨by linarith [(hbox s i).2], by linarith [(hbox s i).1]⟩
  · simp only [colReflAction_apply, Pi.zero_apply, mul_zero, zero_sub]
    cases mask i
    · simpa using hbm s i
    · simp only [↓reduceIte]; exact ⟨by linarith [(hbm s i).2], by linarith [(hbm s i).1]⟩

/-- Every feasible solution of `geomPackingMINLP n d` admits an objective-preserving element in its
reflection-symmetry orbit whose ball-center matrix satisfies `SatisfiesColReflHandling 0`. -/
theorem geomPacking_exists_orbit_colReflHandling (n d : ℕ) {v : Fin (n * d + 1) → ℝ}
    (hv : (geomPackingMINLP n d).IsFeasible v) :
    ∃ γ ∈ (geomPackingMINLP n d).reflectionSymmetryGroup,
      let v' := reflAction (geomPackingMINLP n d).center γ v
      (geomPackingMINLP n d).IsFeasible v' ∧
        (geomPackingMINLP n d).obj v' = (geomPackingMINLP n d).obj v ∧
        SatisfiesColReflHandling 0 (vecToMat v') :=
  exists_orbit_colReflHandling (geomPackingMINLP_center_matIdx n d)
    (geomPacking_isReflectionSymmetry_rowPerm n d) (geomPacking_isReflectionSymmetry_colRefl n d) hv

/-- Every feasible solution of `geomPackingMINLP n d` admits an objective-preserving element in its
reflection-symmetry orbit whose ball-center matrix simultaneously has lexicographically sorted rows,
lexicographically sorted columns, and nonnegative first-row entries. -/
theorem geomPacking_exists_orbit_sorted_firstRow_nonneg (n d : ℕ) {v : Fin (n * d + 1) → ℝ}
    (hv : (geomPackingMINLP n d).IsFeasible v) :
    ∃ γ ∈ (geomPackingMINLP n d).reflectionSymmetryGroup,
      let v' := reflAction (geomPackingMINLP n d).center γ v
      (geomPackingMINLP n d).IsFeasible v' ∧
        (geomPackingMINLP n d).obj v' = (geomPackingMINLP n d).obj v ∧
        RowsLexSorted (vecToMat v') ∧ ColsLexSorted (vecToMat v') ∧
        (∀ (hn : 0 < n) (j : Fin d), 0 ≤ vecToMat v' ⟨0, hn⟩ j) := by
  obtain ⟨π, σ, mask, hrows, hcols, hnonneg⟩ :=
    exists_rowPerm_colPerm_colRefl_sorted_firstRow_nonneg 0 (vecToMat v)
  let P := geomPackingMINLP n d
  let γ := matColReflSignedPerm n d mask * (matColSignedPerm n d σ * matRowSignedPerm n d π)
  have hmem : γ ∈ P.reflectionSymmetryGroup := Subgroup.mul_mem _
    ((P.mem_reflectionSymmetryGroup_iff _).mpr (geomPacking_isReflectionSymmetry_colRefl n d mask))
    (Subgroup.mul_mem _
      ((P.mem_reflectionSymmetryGroup_iff _).mpr (geomPacking_isReflectionSymmetry_colPerm n d σ))
      ((P.mem_reflectionSymmetryGroup_iff _).mpr (geomPacking_isReflectionSymmetry_rowPerm n d π)))
  have hsym := (P.isGeneralSymmetry_iff _).mp
    ((P.isReflectionSymmetry_iff _).mp ((P.mem_reflectionSymmetryGroup_iff _).mp hmem))
  refine ⟨γ, hmem, (hsym.1 v).mpr hv, hsym.2 v, ?_⟩
  have hmat : vecToMat (reflAction P.center γ v) =
      colReflAction (fun _ ↦ 0) mask (colPermAction σ (rowPermAction π (vecToMat v))) := by
    rw [reflAction_mul, reflAction_mul,
      (reflAction_matColReflSignedPerm (geomPackingMINLP_center_matIdx n d) mask _).1,
      (reflAction_matColSignedPerm (geomPackingMINLP_center_matIdx n d) σ _).1,
      (reflAction_matRowSignedPerm (geomPackingMINLP_center_matIdx n d) π v).1]; rfl
  rw [hmat]; exact ⟨hrows, hcols, hnonneg⟩

end GeometricPacking

section KissingNumber

/-- `MINLP` formulation of the kissing number optimization problem: place `n` spheres in `ℝ^d`
touching the origin-centered unit sphere (`∑_i (x^s_i)^2 = 4`,
`8 - 2 ∑_i x^s_i x^t_i ≥ 4 α`, `x^s_i ∈ [-2, 2]`, `α ∈ [0, 1]`), maximizing `α`. -/
def kissingNumberMINLP (n d : ℕ) : MINLP (n * d + 1) (2 * n + n * n) where
  c k := if k = auxIdx n d then -1 else 0
  g k v :=
    if hk : k.val < n then
      (∑ i : Fin d, (vecToMat v ⟨k.val, hk⟩ i) ^ 2) - 4
    else if hk1 : k.val < 2 * n then
      4 - ∑ i : Fin d, (vecToMat v ⟨k.val - n, by omega⟩ i) ^ 2
    else
      let p := finProdFinEquiv.symm ⟨k.val - 2 * n, by omega⟩
      if p.1 < p.2 then
        4 * vecAux v - (8 - 2 * ∑ i : Fin d, vecToMat v p.1 i * vecToMat v p.2 i)
      else 0
  lower k := if k.val < n * d then ((-2 : ℝ) : WithBot ℝ) else ((0 : ℝ) : WithBot ℝ)
  upper k := if k.val < n * d then ((2 : ℝ) : WithTop ℝ) else ((1 : ℝ) : WithTop ℝ)
  intVars := ∅

/-- Linear objective of `kissingNumberMINLP n d` equals `-vecAux v` (minimizing `-α`). -/
@[simp, grind =] theorem kissingNumberMINLP_obj (n d : ℕ) (v : Fin (n * d + 1) → ℝ) :
    (kissingNumberMINLP n d).obj v = -vecAux v := by
  have h := single_coord_obj (kissingNumberMINLP n d) (auxIdx n d) (-1) (fun _ ↦ rfl) v
  rw [vecAux_apply]; linarith

/-- Every matrix variable in `kissingNumberMINLP n d` has domain reflection center `0`. -/
@[simp, grind =] theorem kissingNumberMINLP_center_matIdx (n d : ℕ) (s : Fin n) (i : Fin d) :
    (kissingNumberMINLP n d).center (matIdx n d s i) = 0 := by
  have h := (kissingNumberMINLP n d).center_coe_coe (i := matIdx n d s i) (a := -2) (b := 2)
    (by simp [kissingNumberMINLP]) (by simp [kissingNumberMINLP])
  linarith

/-- Squared Euclidean distance identity on the radius-`2` sphere `∑_i (x_i)^2 = 4`:
`∑_i (x_i - y_i)^2 = 8 - 2 ∑_i x_i y_i`. -/
theorem kissing_sqDist_eq {d : ℕ} {x y : Fin d → ℝ}
    (hx : ∑ i : Fin d, (x i) ^ 2 = 4) (hy : ∑ i : Fin d, (y i) ^ 2 = 4) :
    ∑ i : Fin d, (x i - y i) ^ 2 = 8 - 2 * ∑ i : Fin d, x i * y i := by
  have hexp : ∀ i : Fin d, (x i - y i) ^ 2 = (x i) ^ 2 + (y i) ^ 2 - 2 * (x i * y i) :=
    fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy]; ring

/-- Explicit feasibility characterization of `kissingNumberMINLP n d`. -/
theorem kissingNumberMINLP_isFeasible_iff (n d : ℕ) (v : Fin (n * d + 1) → ℝ) :
    (kissingNumberMINLP n d).IsFeasible v ↔
      (∀ s : Fin n, ∑ i : Fin d, (vecToMat v s i) ^ 2 = 4) ∧
      (∀ s t : Fin n, s < t →
        4 * vecAux v ≤ 8 - 2 * ∑ i : Fin d, vecToMat v s i * vecToMat v t i) ∧
      (∀ s i, -2 ≤ vecToMat v s i ∧ vecToMat v s i ≤ 2) ∧
      (0 ≤ vecAux v ∧ vecAux v ≤ 1) := by
  rw [MINLP.isFeasible_iff]
  constructor
  · rintro ⟨hg, hb, _⟩
    have ⟨hbm, hba⟩ := (forall_mat_bounds_iff v).mp hb
    refine ⟨fun s ↦ ?_, fun s t hst ↦ ?_, hbm,
      ⟨WithBot.coe_le_coe.mp hba.1, WithTop.coe_le_coe.mp hba.2⟩⟩
    · have hs_lt := s.isLt
      have h1 := hg ⟨s.val, by omega⟩; have h2 := hg ⟨n + s.val, by omega⟩
      simp only [kissingNumberMINLP, hs_lt, ↓reduceDIte, Fin.eta] at h1
      simp only [kissingNumberMINLP, show ¬ n + s.val < n by omega,
        show n + s.val < 2 * n by omega, ↓reduceDIte] at h2
      have hs : (⟨n + s.val - n, by omega⟩ : Fin n) = s := Fin.ext (by simp)
      rw [hs] at h2; linarith
    · have hp_lt := (finProdFinEquiv (s, t)).isLt
      let k : Fin (2 * n + n * n) := ⟨2 * n + (finProdFinEquiv (s, t)).val, by omega⟩
      have hk := hg k
      simp only [kissingNumberMINLP, show ¬ k.val < n by dsimp [k]; omega,
        show ¬ k.val < 2 * n by dsimp [k]; omega, ↓reduceDIte] at hk
      have hfin : (⟨k.val - 2 * n, by dsimp [k]; omega⟩ : Fin (n * n)) = finProdFinEquiv (s, t) :=
        Fin.ext (by simp [k])
      rw [hfin, finProdFinEquiv.symm_apply_apply] at hk
      simp only [hst, ↓reduceIte] at hk; linarith
  · rintro ⟨hsph, hpair, hbm, ha⟩
    refine ⟨fun k ↦ ?_, (forall_mat_bounds_iff v).mpr
      ⟨hbm, WithBot.coe_le_coe.mpr ha.1, WithTop.coe_le_coe.mpr ha.2⟩, fun _ h ↦ h.elim⟩
    simp only [kissingNumberMINLP]
    split_ifs with hk0 hk1 hlt
    · linarith [hsph ⟨k.val, hk0⟩]
    · linarith [hsph ⟨k.val - n, by omega⟩]
    · linarith [hpair _ _ hlt]
    · exact le_rfl

private lemma kissingNumber_rowPerm_fwd (n d : ℕ) (π : Equiv.Perm (Fin n))
    (v : Fin (n * d + 1) → ℝ) (hv : (kissingNumberMINLP n d).IsFeasible v) :
    (kissingNumberMINLP n d).IsFeasible
      (reflAction (kissingNumberMINLP n d).center (matRowSignedPerm n d π) v) := by
  obtain ⟨hm, ha⟩ := reflAction_matRowSignedPerm (kissingNumberMINLP_center_matIdx n d) π v
  rw [kissingNumberMINLP_isFeasible_iff] at hv ⊢
  obtain ⟨hsph, hpair, hbm, hba⟩ := hv
  rw [hm, ha]; simp only [rowPermAction_apply]
  refine ⟨fun s ↦ hsph (π⁻¹ s), forall_lt_perm_imp (fun s t hst ↦ ?_) π⁻¹ hpair,
    fun s i ↦ hbm (π⁻¹ s) i, hba⟩
  have hsum : (∑ i : Fin d, vecToMat v t i * vecToMat v s i) =
      ∑ i : Fin d, vecToMat v s i * vecToMat v t i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

/-- Every row (sphere) permutation is a reflection symmetry of `kissingNumberMINLP`. -/
theorem kissingNumber_isReflectionSymmetry_rowPerm (n d : ℕ) (π : Equiv.Perm (Fin n)) :
    (kissingNumberMINLP n d).IsReflectionSymmetry (matRowSignedPerm n d π) :=
  isReflectionSymmetry_of_forward (kissingNumber_rowPerm_fwd n d π)
    (matRowSignedPerm_inv n d π ▸ kissingNumber_rowPerm_fwd n d π⁻¹) fun v ↦ by
      rw [kissingNumberMINLP_obj, kissingNumberMINLP_obj,
        (reflAction_matRowSignedPerm (kissingNumberMINLP_center_matIdx n d) π v).2]

private lemma kissingNumber_colPerm_fwd (n d : ℕ) (σ : Equiv.Perm (Fin d))
    (v : Fin (n * d + 1) → ℝ) (hv : (kissingNumberMINLP n d).IsFeasible v) :
    (kissingNumberMINLP n d).IsFeasible
      (reflAction (kissingNumberMINLP n d).center (matColSignedPerm n d σ) v) := by
  obtain ⟨hm, ha⟩ := reflAction_matColSignedPerm (kissingNumberMINLP_center_matIdx n d) σ v
  rw [kissingNumberMINLP_isFeasible_iff] at hv ⊢
  obtain ⟨hsph, hpair, hbm, hba⟩ := hv
  rw [hm, ha]; simp only [colPermAction_apply]
  refine ⟨fun s ↦ ?_, fun s t hst ↦ ?_, fun s i ↦ hbm s (σ⁻¹ i), hba⟩
  · rw [Equiv.sum_comp σ⁻¹ (fun i ↦ (vecToMat v s i) ^ 2)]; exact hsph s
  · rw [Equiv.sum_comp σ⁻¹ (fun i ↦ vecToMat v s i * vecToMat v t i)]; exact hpair s t hst

/-- Every column (coordinate) permutation is a reflection symmetry of `kissingNumberMINLP`. -/
theorem kissingNumber_isReflectionSymmetry_colPerm (n d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (kissingNumberMINLP n d).IsReflectionSymmetry (matColSignedPerm n d σ) :=
  isReflectionSymmetry_of_forward (kissingNumber_colPerm_fwd n d σ)
    (matColSignedPerm_inv n d σ ▸ kissingNumber_colPerm_fwd n d σ⁻¹) fun v ↦ by
      rw [kissingNumberMINLP_obj, kissingNumberMINLP_obj,
        (reflAction_matColSignedPerm (kissingNumberMINLP_center_matIdx n d) σ v).2]

/-- Every column reflection bitmask is a reflection symmetry of `kissingNumberMINLP`. -/
theorem kissingNumber_isReflectionSymmetry_colRefl (n d : ℕ) (mask : Fin d → Bool) :
    (kissingNumberMINLP n d).IsReflectionSymmetry (matColReflSignedPerm n d mask) := by
  refine isReflectionSymmetry_of_involutive (matColReflSignedPerm_inv n d mask) (fun v hv ↦ ?_)
    fun v ↦ by rw [kissingNumberMINLP_obj, kissingNumberMINLP_obj,
      (reflAction_matColReflSignedPerm (kissingNumberMINLP_center_matIdx n d) mask v).2]
  obtain ⟨hm, ha⟩ := reflAction_matColReflSignedPerm (kissingNumberMINLP_center_matIdx n d) mask v
  rw [kissingNumberMINLP_isFeasible_iff] at hv ⊢
  obtain ⟨hsph, hpair, hbm, hba⟩ := hv
  rw [hm, ha]; refine ⟨fun s ↦ ?_, fun s t hst ↦ ?_, fun s i ↦ ?_, hba⟩
  · rw [show (∑ i : Fin d, (colReflAction 0 mask (vecToMat v) s i) ^ 2) =
      ∑ i : Fin d, (vecToMat v s i) ^ 2 from Finset.sum_congr rfl fun i _ ↦ by
        simp only [colReflAction_apply, Pi.zero_apply, mul_zero, zero_sub]; cases mask i <;> simp]
    exact hsph s
  · rw [show (∑ i : Fin d,
        colReflAction 0 mask (vecToMat v) s i * colReflAction 0 mask (vecToMat v) t i) =
      ∑ i : Fin d, vecToMat v s i * vecToMat v t i from Finset.sum_congr rfl fun i _ ↦ by
        simp only [colReflAction_apply, Pi.zero_apply, mul_zero, zero_sub]; cases mask i <;> simp]
    exact hpair s t hst
  · simp only [colReflAction_apply, Pi.zero_apply, mul_zero, zero_sub]
    cases mask i
    · simpa using hbm s i
    · simp only [↓reduceIte]; exact ⟨by linarith [(hbm s i).2], by linarith [(hbm s i).1]⟩

/-- Every feasible solution of `kissingNumberMINLP n d` admits an objective-preserving element in
its reflection-symmetry orbit whose sphere-center matrix satisfies `SatisfiesColReflHandling 0`. -/
theorem kissingNumber_exists_orbit_colReflHandling (n d : ℕ) {v : Fin (n * d + 1) → ℝ}
    (hv : (kissingNumberMINLP n d).IsFeasible v) :
    ∃ γ ∈ (kissingNumberMINLP n d).reflectionSymmetryGroup,
      let v' := reflAction (kissingNumberMINLP n d).center γ v
      (kissingNumberMINLP n d).IsFeasible v' ∧
        (kissingNumberMINLP n d).obj v' = (kissingNumberMINLP n d).obj v ∧
        SatisfiesColReflHandling 0 (vecToMat v') :=
  exists_orbit_colReflHandling (kissingNumberMINLP_center_matIdx n d)
    (kissingNumber_isReflectionSymmetry_rowPerm n d)
    (kissingNumber_isReflectionSymmetry_colRefl n d) hv

end KissingNumber

section SymmetrySettingsHierarchy

/-- First-row non-increasing inequality setting (`M 0 j₁ ≥ M 0 j₂` for `j₁ ≤ j₂` when `0 < p`). -/
def SymSetting1 {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∀ (hp : 0 < p) (j₁ j₂ : Fin q), j₁ ≤ j₂ → M ⟨0, hp⟩ j₂ ≤ M ⟨0, hp⟩ j₁

/-- First-row non-increasing and nonnegativity setting (`SymSetting1` plus `0 ≤ M 0 j`). -/
def SymSetting2 {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  SymSetting1 M ∧ ∀ (hp : 0 < p) (j : Fin q), 0 ≤ M ⟨0, hp⟩ j

/-- First-row non-increasing, first-row nonnegativity, and first-column non-increasing setting. -/
def SymSetting3 {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  SymSetting2 M ∧ ∀ (hq : 0 < q) (i₁ i₂ : Fin p), i₁ ≤ i₂ → M i₂ ⟨0, hq⟩ ≤ M i₁ ⟨0, hq⟩

/-- Nested upper-half nonnegativity setting (`0 ≤ M i j` for `i < reflBlockSize p (j + 1)`). -/
def SymSetting4 {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∀ (j : Fin q) (i : Fin p), i.val < reflBlockSize p (j.val + 1) → 0 ≤ M i j

/-- Nested upper-half nonnegativity plus first-column monotonicity on each of the `q + 1` blocks. -/
def SymSetting5 {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  SymSetting4 M ∧
    (∀ (hq : 0 < q) (j : Fin q) (i₁ i₂ : Fin p),
      reflBlockSize p (j.val + 1) ≤ i₁.val → i₁ ≤ i₂ → i₂.val < reflBlockSize p j.val →
      M i₂ ⟨0, hq⟩ ≤ M i₁ ⟨0, hq⟩) ∧
    (∀ (hq : 0 < q) (i₁ i₂ : Fin p),
      i₁ ≤ i₂ → i₂.val < reflBlockSize p q → M i₂ ⟨0, hq⟩ ≤ M i₁ ⟨0, hq⟩)

/-- Combined inequality setting requiring both `SymSetting1` and `SymSetting5`. -/
def SymSetting6 {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : Prop := SymSetting1 M ∧ SymSetting5 M

/-- `SymSetting2` implies `SymSetting1`. -/
theorem symSetting2_to_symSetting1 {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} (h : SymSetting2 M) :
    SymSetting1 M := h.1

/-- `SymSetting3` implies `SymSetting2`. -/
theorem symSetting3_to_symSetting2 {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} (h : SymSetting3 M) :
    SymSetting2 M := h.1

/-- `SymSetting3` implies `SymSetting1`. -/
theorem symSetting3_to_symSetting1 {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} (h : SymSetting3 M) :
    SymSetting1 M := h.1.1

/-- `SymSetting5` implies `SymSetting4`. -/
theorem symSetting5_to_symSetting4 {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} (h : SymSetting5 M) :
    SymSetting4 M := h.1

/-- `SatisfiesColReflHandling 0` implies `SymSetting5`. -/
theorem satisfiesColReflHandling_to_symSetting5 {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ}
    (h : SatisfiesColReflHandling 0 M) : SymSetting5 M := by
  obtain ⟨h4, hmid, htop⟩ := satisfiesColReflHandling_iff.mp h
  exact ⟨h4, fun hq j i₁ i₂ hlo hle hhi ↦ lexGe_zero_le hq (hmid j i₁ i₂ hlo hle hhi),
    fun hq i₁ i₂ hle hhi ↦ lexGe_zero_le hq (htop i₁ i₂ hle hhi)⟩

/-- Every real `p × q` matrix admits a row permutation, column permutation, and column reflections
around `0` achieving `SymSetting3`. -/
theorem exists_rowPerm_colPerm_colRefl_symSetting3 {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    ∃ (π : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) (s : Fin q → Bool),
      SymSetting3 (colReflAction 0 s (colPermAction σ (rowPermAction π M))) := by
  obtain ⟨π, σ, s, hrows, hcols, hnonneg⟩ :=
    exists_rowPerm_colPerm_colRefl_sorted_firstRow_nonneg 0 M
  change RowsLexSorted (colReflAction 0 s _) at hrows
  change ColsLexSorted (colReflAction 0 s _) at hcols
  refine ⟨π, σ, s, ⟨⟨fun hp j₁ j₂ hle ↦ ?_, hnonneg⟩, fun hq i₁ i₂ hle ↦ ?_⟩⟩
  · exact lexGe_zero_le hp (rowsLexSorted_iff.mp (colsLexSorted_iff.mp hcols) j₁ j₂ hle)
  · exact lexGe_zero_le hq (rowsLexSorted_iff.mp hrows i₁ i₂ hle)

/-- `counterexampleMat3` refutes universal validity of `SymSetting6`: no row permutation, column
permutation, and column reflections around `0` satisfy `SymSetting6`. -/
theorem not_exists_symSetting6_counterexampleMat3 :
    ¬ ∃ (π : Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
      SymSetting6 (colReflAction 0 s (colPermAction σ (rowPermAction π counterexampleMat3))) := by
  rintro ⟨π, σ, s, h1, h4, _, _⟩
  refine not_exists_colRefl_and_firstRow_sorted_counterexampleMat3 ⟨π, σ, s, ?_⟩
  exact ⟨h4 0 0 (by decide), h4 0 1 (by decide), h4 1 0 (by decide), h4 2 0 (by decide),
    h1 (by decide) 0 1 (by decide), h1 (by decide) 1 2 (by decide)⟩

end SymmetrySettingsHierarchy

end Papers.arxiv_2405_08379
