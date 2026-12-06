module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumalya Joardar, Atibur Rahaman, "Twisted
   edge Laplacians on finite graphs from a K\"{a}hler structure", arXiv:2407.11400,
   https://arxiv.org/abs/2407.11400v1, DOI: https://doi.org/10.1016/j.geomphys.2025.105719.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11400.TwistedEdgeLaplacian
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Spectrum of the Unit-Potential Twisted Edge Laplacian on Out-Regular Graphs

This module formalizes Section 4 and Figure 1 of
Joardar and Rahaman (*Twisted Edge Laplacians on finite graphs from a Kähler structure*,
`arXiv:2407.11400v1`) under standard Lean axioms:

- `IsOutRegular`, `unitPotentialLaplacianMatrix`,
  `hasEigenvalue_unitPotentialLaplacian_iff_matrix`: $d$-out-regular finite directed graphs on
  `ZMod n`, the matrix representation of `unitPotentialLaplacian` in `edgeBasis`, block-entry
  formulas, and uniform row and column sums equal to `(d + 1) ^ 2`.
- `blockMatrix_graphAdjacency_counterexample`, `blockMatrix_twoGon_counterexample`:
  counterexamples to the literal block description in Section 4 (`K_4` on `ZMod 4` where adjacent
  vertices `(0, 2)` give a zero off-diagonal block, and the directed `2`-gon where off-diagonal
  block entries equal `2`).
- `eigenvalue_unitPotentialLaplacian_mem_Icc_of_isOutRegular`,
  `hasEigenvalue_unitPotentialLaplacian_sq_of_isOutRegular`,
  `not_hasEigenvalue_of_outRegular_zero`: Lemma `\label{regular}` showing every eigenvalue of a
  `d`-out-regular graph lies in `[0, (d + 1)^2]` (via Hilbert positivity and Gershgorin's row disk
  theorem) and `(d + 1)^2` is attained whenever `1 ≤ d` (failing at `d = 0` since `E = ∅`).
- `directedNGonEdges`, `polygonLaplacianFirstRow`,
  `hasEigenvalue_unitPotentialLaplacian_directedNGon_iff`,
  `charpoly_unitPotentialLaplacian_directedNGon`,
  `hasEigenvalue_unitPotentialLaplacian_directedNGon_zero_iff`,
  `isUnit_unitPotentialLaplacian_directedNGon_iff`: Figure 1 and Lemma `\label{regulargon}`
  identifying the circulant spectrum and characteristic polynomial
  `∏_{j : Fin n} (X - (2 + 2 cos(2πj / n)))` of the directed `n`-gon, together with
  `0`-eigenvalue and invertibility parity characterizations and `n = 3, 4` checks.
-/

public section

namespace Papers.arxiv_2407_11400

open scoped BigOperators Matrix InnerProductSpace

noncomputable section

/-! ### 1. Out-Regular Graphs and Matrix Representation of `unitPotentialLaplacian` -/

/-- A finite directed graph `(ZMod n, E)` is `d`-out-regular if every vertex `μ : ZMod n` has
out-degree `outDeg n E μ = d`. -/
def IsOutRegular (n : ℕ) (E : Finset (ZMod n × ZMod n)) (d : ℕ) : Prop :=
  ∀ μ : ZMod n, outDeg n E μ = d

theorem isOutRegular_def (n : ℕ) (E : Finset (ZMod n × ZMod n)) (d : ℕ) :
    IsOutRegular n E d ↔ ∀ μ : ZMod n, outDeg n E μ = d :=
  Iff.rfl

theorem isOutRegular_iff (n : ℕ) (E : Finset (ZMod n × ZMod n)) (d : ℕ) :
    IsOutRegular n E d ↔ ∀ μ : ZMod n, outDeg n E μ = d :=
  Iff.rfl

private lemma outDeg_eq_nat_sum (n : ℕ) (E : Finset (ZMod n × ZMod n)) (μ : ZMod n) :
    outDeg n E μ = ∑ p ∈ E, if p.1 = μ then 1 else 0 := by
  apply Nat.cast_injective (R := ℂ)
  rw [outDeg_eq_sum_ite, Finset.sum_coe_sort E (fun p ↦ if p.1 = μ then (1 : ℂ) else 0),
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- Matrix of `unitPotentialLaplacian n E` in the edge basis `edgeBasis (ZMod n) E`. -/
def unitPotentialLaplacianMatrix (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n)) :
    Matrix ↥E ↥E ℂ :=
  LinearMap.toMatrix (edgeBasis (ZMod n) E) (edgeBasis (ZMod n) E) (unitPotentialLaplacian n E)

theorem unitPotentialLaplacianMatrix_def (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n)) :
    unitPotentialLaplacianMatrix n E =
      LinearMap.toMatrix (edgeBasis (ZMod n) E) (edgeBasis (ZMod n) E)
        (unitPotentialLaplacian n E) := by
  change LinearMap.toMatrix (edgeBasis (ZMod n) E) (edgeBasis (ZMod n) E)
    (unitPotentialLaplacian n E) = _
  rfl

/-- Explicit entry formula for `unitPotentialLaplacianMatrix n E`. -/
@[simp] theorem unitPotentialLaplacianMatrix_apply (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n)) (e f : ↥E) :
    unitPotentialLaplacianMatrix n E e f =
      (if e = f then (1 : ℂ) else 0) +
      (if e.1.1 = f.1.1 then (outDeg n E (e.1.1 - 1) : ℂ) else 0) +
      (if e.1.1 = f.1.1 + 1 then (1 : ℂ) else 0) +
      (if e.1.1 = f.1.1 - 1 then (1 : ℂ) else 0) := by
  rw [unitPotentialLaplacianMatrix_def, LinearMap.toMatrix_apply, edgeBasis_apply,
    edgeBasis_repr_apply, unitPotentialLaplacian_edgeChi_apply]

/-- Action of `unitPotentialLaplacian n E` agrees pointwise with left multiplication by
`unitPotentialLaplacianMatrix n E`. -/
theorem unitPotentialLaplacian_apply_eq_mulVec (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n)) (ξ : EdgeModule (ZMod n) E) (e : ↥E) :
    unitPotentialLaplacian n E ξ e = (unitPotentialLaplacianMatrix n E *ᵥ ⇑ξ) e := by
  conv_lhs => rw [edgeModule_eq_sum_edgeChi ξ]
  rw [map_sum, EdgeModule.sum_apply]
  simp only [map_smul, EdgeModule.smul_complex_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [unitPotentialLaplacianMatrix_def, LinearMap.toMatrix_apply, edgeBasis_apply,
    edgeBasis_repr_apply, mul_comm]

/-- Eigenvalues of `unitPotentialLaplacian n E` coincide with eigenvalues of
`Matrix.toLin' (unitPotentialLaplacianMatrix n E)`. -/
theorem hasEigenvalue_unitPotentialLaplacian_iff_matrix (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n)) (μ : ℂ) :
    Module.End.HasEigenvalue (unitPotentialLaplacian n E) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (unitPotentialLaplacianMatrix n E)) μ := by
  constructor
  · intro hμ
    obtain ⟨ξ, hξ_eig, hξ_ne⟩ := hμ.exists_hasEigenvector
    have hξ_eq : unitPotentialLaplacian n E ξ = μ • ξ :=
      Module.End.mem_eigenspace_iff.mp hξ_eig
    have hx_ne : (⇑ξ : ↥E → ℂ) ≠ 0 := fun h0 ↦
      hξ_ne (EdgeModule.ext_apply fun e ↦ congrFun h0 e)
    have hx_eq : Matrix.toLin' (unitPotentialLaplacianMatrix n E) (⇑ξ) = μ • (⇑ξ) := by
      ext e
      rw [Matrix.toLin'_apply, ← unitPotentialLaplacian_apply_eq_mulVec, hξ_eq]
      rfl
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hx_eq, hx_ne⟩
  · intro hμ
    obtain ⟨x, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
    have hx_eq : Matrix.toLin' (unitPotentialLaplacianMatrix n E) x = μ • x :=
      Module.End.mem_eigenspace_iff.mp hx_eig
    let ξ : EdgeModule (ZMod n) E := ⟨x⟩
    have hξ_ne : ξ ≠ 0 := fun h0 ↦
      hx_ne (funext fun e ↦ congrArg (fun η : EdgeModule (ZMod n) E ↦ η e) h0)
    have hξ_eq : unitPotentialLaplacian n E ξ = μ • ξ := by
      apply EdgeModule.ext_apply
      intro e
      rw [unitPotentialLaplacian_apply_eq_mulVec]
      change (unitPotentialLaplacianMatrix n E *ᵥ x) e = (μ • x) e
      rw [← Matrix.toLin'_apply, hx_eq]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hξ_eq, hξ_ne⟩

private lemma zmod_one_ne_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
  have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
  omega

private lemma zmod_two_ne_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h)
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For `2 ≤ n` and a `d`-out-regular graph, the diagonal block (`e.1.1 = f.1.1`) of
`unitPotentialLaplacianMatrix` has `d + 1` on the diagonal and `d` off the diagonal. -/
theorem unitPotentialLaplacianMatrix_diagBlock_of_isOutRegular {n d : ℕ} [NeZero n]
    (hn : 2 ≤ n) {E : Finset (ZMod n × ZMod n)} (hreg : IsOutRegular n E d)
    {e f : ↥E} (hblk : e.1.1 = f.1.1) :
    unitPotentialLaplacianMatrix n E e f = if e = f then ((d + 1 : ℕ) : ℂ) else (d : ℂ) := by
  have h10 : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero_of_two_le hn
  have hne_add : e.1.1 ≠ f.1.1 + 1 := fun h ↦
    h10 (by linear_combination h.symm.trans hblk)
  have hne_sub : e.1.1 ≠ f.1.1 - 1 := fun h ↦
    h10 (by linear_combination hblk.symm.trans h)
  rw [unitPotentialLaplacianMatrix_apply, hreg (e.1.1 - 1),
    ite_eq_left_iff.mpr (fun h ↦ (h hblk).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hne_add h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hne_sub h).elim)]
  by_cases hef : e = f
  · subst hef; simp [add_comm]
  · simp [hef]

/-- For any `[NeZero n]` and `d`-out-regular graph, the off-diagonal block (`e.1.1 ≠ f.1.1`) entry
of `unitPotentialLaplacianMatrix` equals `(if e.1.1 = f.1.1 + 1 then 1 else 0) +
(if e.1.1 = f.1.1 - 1 then 1 else 0)`. -/
theorem unitPotentialLaplacianMatrix_offDiagBlock_of_isOutRegular {n d : ℕ} [NeZero n]
    {E : Finset (ZMod n × ZMod n)} (_hreg : IsOutRegular n E d)
    {e f : ↥E} (hblk : e.1.1 ≠ f.1.1) :
    unitPotentialLaplacianMatrix n E e f =
      (if e.1.1 = f.1.1 + 1 then (1 : ℂ) else 0) +
      (if e.1.1 = f.1.1 - 1 then (1 : ℂ) else 0) := by
  have hef : e ≠ f := fun h ↦ hblk (congrArg (fun x : ↥E ↦ x.1.1) h)
  rw [unitPotentialLaplacianMatrix_apply,
    ite_eq_right_iff.mpr (fun h ↦ (hef h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hblk h).elim)]
  simp

/-- For `3 ≤ n` and any `e, f : ↥E` with `e.1.1 ≠ f.1.1`, the off-diagonal block entry equals
`1` if `e.1.1 = f.1.1 + 1 ∨ e.1.1 = f.1.1 - 1` and `0` otherwise. -/
theorem unitPotentialLaplacianMatrix_offDiagBlock_of_three_le {n d : ℕ} [NeZero n]
    (hn : 3 ≤ n) {E : Finset (ZMod n × ZMod n)} (hreg : IsOutRegular n E d)
    {e f : ↥E} (hblk : e.1.1 ≠ f.1.1) :
    unitPotentialLaplacianMatrix n E e f =
      if e.1.1 = f.1.1 + 1 ∨ e.1.1 = f.1.1 - 1 then (1 : ℂ) else 0 := by
  rw [unitPotentialLaplacianMatrix_offDiagBlock_of_isOutRegular hreg hblk]
  have h20 : (2 : ZMod n) ≠ 0 := zmod_two_ne_zero_of_three_le hn
  have hne : (f.1.1 + 1 : ZMod n) ≠ f.1.1 - 1 := fun h ↦ h20 (by linear_combination h)
  by_cases h1 : e.1.1 = f.1.1 + 1
  · simp [h1, hne]
  · by_cases h2 : e.1.1 = f.1.1 - 1
    · simp [h2, hne.symm]
    · simp [h1, h2]

private lemma sum_ite_fst_eq {n : ℕ} (E : Finset (ZMod n × ZMod n)) (μ : ZMod n) :
    (∑ e : ↥E, if e.1.1 = μ then (1 : ℂ) else 0) = (outDeg n E μ : ℂ) :=
  (outDeg_eq_sum_ite n E μ).symm

/-- Every row sum of `unitPotentialLaplacianMatrix n E` for a `d`-out-regular graph equals
`((d + 1 : ℕ) : ℂ) ^ 2` (for all `[NeZero n]`, including `n = 1` and `n = 2`). -/
theorem sum_row_unitPotentialLaplacianMatrix_of_isOutRegular {n d : ℕ} [NeZero n]
    {E : Finset (ZMod n × ZMod n)} (hreg : IsOutRegular n E d) (e : ↥E) :
    ∑ f : ↥E, unitPotentialLaplacianMatrix n E e f = ((d + 1 : ℕ) : ℂ) ^ 2 := by
  simp_rw [unitPotentialLaplacianMatrix_apply, hreg (e.1.1 - 1), Finset.sum_add_distrib]
  have hs1 : (∑ f : ↥E, if e = f then (1 : ℂ) else 0) = 1 := by simp
  have hs2 : (∑ f : ↥E, if e.1.1 = f.1.1 then (d : ℂ) else 0) = (d : ℂ) * (d : ℂ) := by
    have ht : ∀ f : ↥E, (if e.1.1 = f.1.1 then (d : ℂ) else 0) =
        (d : ℂ) * (if f.1.1 = e.1.1 then (1 : ℂ) else 0) := fun f ↦ by
      by_cases h : e.1.1 = f.1.1
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [ht, ← Finset.mul_sum, sum_ite_fst_eq, hreg e.1.1]
  have hs3 : (∑ f : ↥E, if e.1.1 = f.1.1 + 1 then (1 : ℂ) else 0) = (d : ℂ) := by
    have hiff : ∀ f : ↥E, (e.1.1 = f.1.1 + 1) ↔ (f.1.1 = e.1.1 - 1) := fun _ ↦
      ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ eq_add_of_sub_eq h.symm⟩
    simp_rw [hiff, sum_ite_fst_eq, hreg (e.1.1 - 1)]
  have hs4 : (∑ f : ↥E, if e.1.1 = f.1.1 - 1 then (1 : ℂ) else 0) = (d : ℂ) := by
    have hiff : ∀ f : ↥E, (e.1.1 = f.1.1 - 1) ↔ (f.1.1 = e.1.1 + 1) := fun _ ↦
      ⟨fun h ↦ eq_add_of_sub_eq h.symm, fun h ↦ eq_sub_of_add_eq h.symm⟩
    simp_rw [hiff, sum_ite_fst_eq, hreg (e.1.1 + 1)]
  rw [hs1, hs2, hs3, hs4]
  push_cast; ring

/-- Every column sum of `unitPotentialLaplacianMatrix n E` for a `d`-out-regular graph equals
`((d + 1 : ℕ) : ℂ) ^ 2` (for all `[NeZero n]`, including `n = 1` and `n = 2`). -/
theorem sum_col_unitPotentialLaplacianMatrix_of_isOutRegular {n d : ℕ} [NeZero n]
    {E : Finset (ZMod n × ZMod n)} (hreg : IsOutRegular n E d) (f : ↥E) :
    ∑ e : ↥E, unitPotentialLaplacianMatrix n E e f = ((d + 1 : ℕ) : ℂ) ^ 2 := by
  simp_rw [unitPotentialLaplacianMatrix_apply]
  have hreg_eq : ∀ e : ↥E, (outDeg n E (e.1.1 - 1) : ℂ) = (d : ℂ) := fun e ↦ by
    rw [hreg (e.1.1 - 1)]
  simp_rw [hreg_eq, Finset.sum_add_distrib]
  have hs1 : (∑ e : ↥E, if e = f then (1 : ℂ) else 0) = 1 := by simp
  have hs2 : (∑ e : ↥E, if e.1.1 = f.1.1 then (d : ℂ) else 0) = (d : ℂ) * (d : ℂ) := by
    have ht : ∀ e : ↥E, (if e.1.1 = f.1.1 then (d : ℂ) else 0) =
        (d : ℂ) * (if e.1.1 = f.1.1 then (1 : ℂ) else 0) := fun e ↦ by
      split_ifs <;> simp
    simp_rw [ht, ← Finset.mul_sum, sum_ite_fst_eq, hreg f.1.1]
  have hs3 : (∑ e : ↥E, if e.1.1 = f.1.1 + 1 then (1 : ℂ) else 0) = (d : ℂ) := by
    rw [sum_ite_fst_eq, hreg (f.1.1 + 1)]
  have hs4 : (∑ e : ↥E, if e.1.1 = f.1.1 - 1 then (1 : ℂ) else 0) = (d : ℂ) := by
    rw [sum_ite_fst_eq, hreg (f.1.1 - 1)]
  rw [hs1, hs2, hs3, hs4]
  push_cast; ring

/-- Counterexample to the block-matrix adjacency claim in Section 4 (`main.tex:558-563`):
on `n = 4` with the loopless complete graph `K_4` (`3`-out-regular), vertices `0` and `2` are
adjacent (`(0, 2) ∈ E`), yet the `(0, 2)`-block entry at `((0, 1), (2, 0))` is `0 ≠ 1`. -/
theorem blockMatrix_graphAdjacency_counterexample :
    let E : Finset (ZMod 4 × ZMod 4) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    IsOutRegular 4 E 3 ∧ ((0 : ZMod 4), (2 : ZMod 4)) ∈ E ∧
      unitPotentialLaplacianMatrix 4 E
        ⟨((0 : ZMod 4), (1 : ZMod 4)), by decide⟩
        ⟨((2 : ZMod 4), (0 : ZMod 4)), by decide⟩ = 0 := by
  dsimp only
  let E : Finset (ZMod 4 × ZMod 4) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hreg : IsOutRegular 4 E 3 := fun μ ↦ by
    rw [outDeg_eq_nat_sum]
    fin_cases μ <;> decide
  refine ⟨hreg, by decide, ?_⟩
  rw [unitPotentialLaplacianMatrix_apply, hreg (0 - 1)]
  simp [(by decide : (0 : ZMod 4) ≠ 2), (by decide : (0 : ZMod 4) ≠ 2 + 1),
    (by decide : (0 : ZMod 4) ≠ 2 - 1)]

/-- Counterexample to the binary `{0, 1}` off-diagonal block claim in Section 4
(`main.tex:558-563`) on `n = 2` for the directed `2`-gon `{(0, 1), (1, 0)}` (`1`-out-regular):
since `(0 : ZMod 2) = 1 + 1 = 1 - 1`, the `(0, 1)`-block entry at `((0, 1), (1, 0))` is `2`. -/
theorem blockMatrix_twoGon_counterexample :
    let E : Finset (ZMod 2 × ZMod 2) := {(0, 1), (1, 0)}
    IsOutRegular 2 E 1 ∧
      unitPotentialLaplacianMatrix 2 E
        ⟨((0 : ZMod 2), (1 : ZMod 2)), by decide⟩
        ⟨((1 : ZMod 2), (0 : ZMod 2)), by decide⟩ = 2 := by
  dsimp only
  let E : Finset (ZMod 2 × ZMod 2) := {(0, 1), (1, 0)}
  have hreg : IsOutRegular 2 E 1 := fun μ ↦ by
    rw [outDeg_eq_nat_sum]
    fin_cases μ <;> decide
  refine ⟨hreg, ?_⟩
  rw [unitPotentialLaplacianMatrix_apply, hreg (0 - 1)]
  simp [(by decide : (0 : ZMod 2) = 1 + 1)]
  norm_num

/-! ### 2. Eigenvalue Bounds for Out-Regular Graphs -/

private lemma unitPotentialLaplacianMatrix_norm_entry {n d : ℕ} [NeZero n]
    {E : Finset (ZMod n × ZMod n)} (hreg : IsOutRegular n E d) (e f : ↥E) :
    ‖unitPotentialLaplacianMatrix n E e f‖ = (unitPotentialLaplacianMatrix n E e f).re := by
  let k : ℕ :=
    (if e = f then 1 else 0) +
    (if e.1.1 = f.1.1 then d else 0) +
    (if e.1.1 = f.1.1 + 1 then 1 else 0) +
    (if e.1.1 = f.1.1 - 1 then 1 else 0)
  have hcast : unitPotentialLaplacianMatrix n E e f = (k : ℂ) := by
    rw [unitPotentialLaplacianMatrix_apply, hreg (e.1.1 - 1)]
    dsimp only [k]
    push_cast
    split_ifs <;> norm_num
  rw [hcast, Complex.norm_natCast, Complex.natCast_re]

/-- `\label{regular}` (spectral bounds): for any `[NeZero n]` and `d`-out-regular directed graph
`(ZMod n, E)`, every eigenvalue `μ` of `unitPotentialLaplacian n E` is real and satisfies
`0 ≤ μ.re ≤ (d + 1)^2`. -/
theorem eigenvalue_unitPotentialLaplacian_mem_Icc_of_isOutRegular {n d : ℕ} [NeZero n]
    {E : Finset (ZMod n × ZMod n)} (hreg : IsOutRegular n E d) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (unitPotentialLaplacian n E) μ) :
    μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨ξ, hξ_eig, hξ_ne⟩ := hμ.exists_hasEigenvector
  have hξ_eq : unitPotentialLaplacian n E ξ = μ • ξ :=
    Module.End.mem_eigenspace_iff.mp hξ_eig
  let x : EdgeHilbert n E := edgeHilbertEquiv n E ξ
  have hx_ne : x ≠ 0 := fun h0 ↦ hξ_ne ((edgeHilbertEquiv n E).injective (by simpa [x] using h0))
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  have hx_eq : twistedEdgeLaplacianHilbert n E (unitPotential n E) x = μ • x := by
    dsimp only [x]
    rw [← edgeHilbertEquiv_twistedEdgeLaplacian, ← unitPotentialLaplacian_def, hξ_eq, map_smul]
  have hinner : ⟪twistedEdgeLaplacianHilbert n E (unitPotential n E) x, x⟫_ℂ =
      starRingEnd ℂ μ * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hx_eq, inner_smul_left, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hnonneg := inner_twistedEdgeLaplacianHilbert_nonneg n E (unitPotential n E) x
  rw [hnonneg, ← Complex.ofReal_pow] at hinner
  have him : μ.im = 0 := by
    have him0 := congrArg Complex.im hinner
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, mul_zero, zero_add] at him0
    nlinarith
  have hre_nonneg : 0 ≤ μ.re := by
    have hre0 := congrArg Complex.re hinner
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im, mul_zero, sub_zero] at hre0
    have hsq : 0 ≤ μ.re * ‖x‖ ^ 2 := by
      rw [← hre0]
      exact sq_nonneg _
    exact nonneg_of_mul_nonneg_left hsq hx_pos
  have hμ_mat : Module.End.HasEigenvalue (Matrix.toLin' (unitPotentialLaplacianMatrix n E)) μ :=
    (hasEigenvalue_unitPotentialLaplacian_iff_matrix n E μ).mp hμ
  obtain ⟨e, he_disk⟩ := Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue hμ_mat
  rw [Matrix.mem_gershgorinRowDisk_iff] at he_disk
  set A := unitPotentialLaplacianMatrix n E
  have hrow_norm : ∑ f : ↥E, ‖A e f‖ = ((d + 1 : ℕ) : ℝ) ^ 2 := by
    simp_rw [A, unitPotentialLaplacianMatrix_norm_entry hreg e, ← Complex.re_sum,
      sum_row_unitPotentialLaplacianMatrix_of_isOutRegular hreg e]
    norm_cast
  have hnorm_le : ‖μ‖ ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
    calc ‖μ‖ = ‖(μ - A e e) + A e e‖ := by ring_nf
      _ ≤ ‖μ - A e e‖ + ‖A e e‖ := norm_add_le _ _
      _ ≤ A.offDiagRowSum e + ‖A e e‖ := add_le_add he_disk le_rfl
      _ = ∑ f : ↥E, ‖A e f‖ := by
        rw [Matrix.offDiagRowSum_def, add_comm,
          Finset.add_sum_erase Finset.univ (fun f ↦ ‖A e f‖) (Finset.mem_univ e)]
      _ = ((d + 1 : ℕ) : ℝ) ^ 2 := hrow_norm
  have hre_le : μ.re ≤ ((d + 1 : ℕ) : ℝ) ^ 2 :=
    (Complex.re_le_norm μ).trans hnorm_le
  exact ⟨him, hre_nonneg, hre_le⟩

/-- `\label{regular}` (top eigenvalue): for any `[NeZero n]`, `1 ≤ d`, and `d`-out-regular
graph `(ZMod n, E)`, `((d + 1 : ℕ) : ℂ) ^ 2` is an eigenvalue of `unitPotentialLaplacian n E`,
with all-ones eigenvector `∑ e : ↥E, edgeChi E e`. -/
theorem hasEigenvalue_unitPotentialLaplacian_sq_of_isOutRegular {n d : ℕ} [NeZero n] (hd : 1 ≤ d)
    {E : Finset (ZMod n × ZMod n)} (hreg : IsOutRegular n E d) :
    Module.End.HasEigenvalue (unitPotentialLaplacian n E) (((d + 1 : ℕ) : ℂ) ^ 2) := by
  have hsum_pos : 0 < ∑ p ∈ E, if p.1 = 0 then 1 else 0 := by
    rw [← outDeg_eq_nat_sum, hreg 0]
    exact hd
  have hE_ne : E.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum_pos
    exact Nat.lt_irrefl 0 hsum_pos
  obtain ⟨p, hpE⟩ := hE_ne
  let e₀ : ↥E := ⟨p, hpE⟩
  let ξ₀ : EdgeModule (ZMod n) E := ∑ e : ↥E, edgeChi E e
  have hξ₀_apply : ∀ e : ↥E, ξ₀ e = 1 := fun e ↦ by
    dsimp only [ξ₀]
    simp [EdgeModule.sum_apply, edgeChi_apply]
  have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦ by
    have h1 := hξ₀_apply e₀
    rw [h0, EdgeModule.zero_apply] at h1
    exact zero_ne_one h1
  have hξ₀_eig : unitPotentialLaplacian n E ξ₀ = (((d + 1 : ℕ) : ℂ) ^ 2) • ξ₀ := by
    apply EdgeModule.ext_apply
    intro e
    rw [unitPotentialLaplacian_apply_eq_mulVec, EdgeModule.smul_complex_apply, hξ₀_apply e,
      mul_one]
    simp only [Matrix.mulVec, dotProduct, hξ₀_apply, mul_one]
    exact sum_row_unitPotentialLaplacianMatrix_of_isOutRegular hreg e
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hξ₀_eig, hξ₀_ne⟩

/-- When `d = 0`, any `0`-out-regular graph has empty edge set `E = ∅`. -/
theorem eq_empty_of_isOutRegular_zero {n : ℕ} {E : Finset (ZMod n × ZMod n)}
    (hreg : IsOutRegular n E 0) : E = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hzero : (∑ q ∈ E, if q.1 = p.1 then 1 else 0) = 0 := by
    rw [← outDeg_eq_nat_sum, hreg p.1]
  have hpos : 0 < ∑ q ∈ E, if q.1 = p.1 then 1 else 0 := by
    rw [← Finset.add_sum_erase E (fun q ↦ if q.1 = p.1 then 1 else 0) hp]
    simp
  omega

/-- Sharpness of `1 ≤ d` in `\label{regular}`: when `d = 0`, `EdgeModule (ZMod n) E` is trivial,
so `unitPotentialLaplacian n E` has no eigenvalues. -/
theorem not_hasEigenvalue_of_outRegular_zero {n : ℕ} [NeZero n]
    {E : Finset (ZMod n × ZMod n)} (hreg : IsOutRegular n E 0) (μ : ℂ) :
    ¬ Module.End.HasEigenvalue (unitPotentialLaplacian n E) μ := by
  intro hμ
  obtain ⟨ξ, -, hξ_ne⟩ := hμ.exists_hasEigenvector
  have hE : E = ∅ := eq_empty_of_isOutRegular_zero hreg
  subst hE
  apply hξ_ne
  apply EdgeModule.ext_apply
  intro e
  exact False.elim (Finset.notMem_empty e.1 e.2)

/-! ### 3. Directed Regular `n`-Gon (`Figure 1`) -/

/-- Edge set `{(μ, μ + 1) | μ ∈ ZMod n}` of the directed regular `n`-gon (`Figure 1`). -/
def directedNGonEdges (n : ℕ) : Finset (ZMod n × ZMod n) :=
  (Finset.univ : Finset (Fin n)).image fun μ : Fin n ↦ ((μ : ZMod n), (μ : ZMod n) + 1)

theorem directedNGonEdges_def (n : ℕ) :
    directedNGonEdges n =
      ((Finset.univ : Finset (Fin n)).image fun μ : Fin n ↦
        ((μ : ZMod n), (μ : ZMod n) + 1)) := by
  change ((Finset.univ : Finset (Fin n)).image fun μ : Fin n ↦
    ((μ : ZMod n), (μ : ZMod n) + 1)) = _
  rfl

private lemma fin_natCast_zmod_inj {n : ℕ} :
    Function.Injective (fun k : Fin n ↦ (k : ZMod n)) := fun a b h ↦ by
  have : NeZero n := ⟨Nat.ne_of_gt a.pos⟩
  exact Fin.ext (by
    simpa [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] using
      congrArg ZMod.val h)

@[simp] theorem mem_directedNGonEdges {n : ℕ} [NeZero n] (p : ZMod n × ZMod n) :
    p ∈ directedNGonEdges n ↔ p.2 = p.1 + 1 := by
  rw [directedNGonEdges_def, Finset.mem_image]
  constructor
  · rintro ⟨μ, -, rfl⟩
    rfl
  · intro hp
    refine ⟨⟨p.1.val, ZMod.val_lt p.1⟩, Finset.mem_univ _, ?_⟩
    exact Prod.ext (ZMod.natCast_zmod_val p.1) (by rw [ZMod.natCast_zmod_val, hp])

@[simp] theorem card_directedNGonEdges (n : ℕ) :
    (directedNGonEdges n).card = n := by
  rw [directedNGonEdges_def, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact fin_natCast_zmod_inj (congrArg Prod.fst hij)

/-- Every vertex of the directed `n`-gon has out-degree `1`. -/
@[simp] theorem outDeg_directedNGonEdges (n : ℕ) [NeZero n] (μ : ZMod n) :
    outDeg n (directedNGonEdges n) μ = 1 := by
  rw [outDeg_eq_nat_sum, directedNGonEdges_def, Finset.sum_image]
  · let k : Fin n := ⟨μ.val, ZMod.val_lt μ⟩
    have hk_eq : (k : ZMod n) = μ := ZMod.natCast_zmod_val μ
    have hk : ∀ i : Fin n, ((i : ZMod n) = μ) ↔ i = k := fun i ↦ by
      rw [← hk_eq, fin_natCast_zmod_inj.eq_iff]
    simp [hk]
  · intro i _ j _ hij
    exact fin_natCast_zmod_inj (congrArg Prod.fst hij)

/-- The directed regular `n`-gon is `1`-out-regular for every `[NeZero n]`. -/
theorem isOutRegular_directedNGonEdges (n : ℕ) [NeZero n] :
    IsOutRegular n (directedNGonEdges n) 1 :=
  fun μ ↦ outDeg_directedNGonEdges n μ

/-- Equivalence `Fin n ≃ ↥(directedNGonEdges n)` indexing edges of the directed `n`-gon by
source vertex `k : Fin n`. -/
def directedNGonEdgeEquivFin (n : ℕ) [NeZero n] : Fin n ≃ ↥(directedNGonEdges n) where
  toFun k := ⟨((k : ZMod n), (k : ZMod n) + 1), (mem_directedNGonEdges _).mpr rfl⟩
  invFun e := ⟨e.1.1.val, ZMod.val_lt e.1.1⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  right_inv e := Subtype.ext (Prod.ext (ZMod.natCast_zmod_val e.1.1) (by
    simp only [ZMod.natCast_zmod_val]
    exact ((mem_directedNGonEdges e.1).mp e.2).symm))

@[simp] theorem directedNGonEdgeEquivFin_apply_fst (n : ℕ) [NeZero n] (k : Fin n) :
    (directedNGonEdgeEquivFin n k).1.1 = (k : ZMod n) := by
  change (⟨((k : ZMod n), (k : ZMod n) + 1), _⟩ : ↥(directedNGonEdges n)).1.1 = _
  rfl

@[simp] theorem directedNGonEdgeEquivFin_apply_snd (n : ℕ) [NeZero n] (k : Fin n) :
    (directedNGonEdgeEquivFin n k).1.2 = (k : ZMod n) + 1 := by
  change (⟨((k : ZMod n), (k : ZMod n) + 1), _⟩ : ↥(directedNGonEdges n)).1.2 = _
  rfl

/-- First row `(2, 1, 0, ..., 0, 1)` of the circulant matrix of `unitPotentialLaplacian` on the
directed `n`-gon (summing coincident terms cleanly when `n = 1` or `n = 2`). -/
def polygonLaplacianFirstRow (n : ℕ) (k : Fin n) : ℂ :=
  (if (k : ZMod n) = 0 then (2 : ℂ) else 0) +
  (if (k : ZMod n) = 1 then (1 : ℂ) else 0) +
  (if (k : ZMod n) = -1 then (1 : ℂ) else 0)

theorem polygonLaplacianFirstRow_def (n : ℕ) (k : Fin n) :
    polygonLaplacianFirstRow n k =
      (if (k : ZMod n) = 0 then (2 : ℂ) else 0) +
      (if (k : ZMod n) = 1 then (1 : ℂ) else 0) +
      (if (k : ZMod n) = -1 then (1 : ℂ) else 0) := by
  change (if (k : ZMod n) = 0 then (2 : ℂ) else 0) +
    (if (k : ZMod n) = 1 then (1 : ℂ) else 0) +
    (if (k : ZMod n) = -1 then (1 : ℂ) else 0) = _
  rfl

@[simp] theorem polygonLaplacianFirstRow_apply (n : ℕ) (k : Fin n) :
    polygonLaplacianFirstRow n k =
      (if (k : ZMod n) = 0 then (2 : ℂ) else 0) +
      (if (k : ZMod n) = 1 then (1 : ℂ) else 0) +
      (if (k : ZMod n) = -1 then (1 : ℂ) else 0) :=
  polygonLaplacianFirstRow_def n k

private lemma fin_natCast_zmod_sub {n : ℕ} [NeZero n] (i j : Fin n) :
    ((j - i : Fin n) : ZMod n) = (j : ZMod n) - (i : ZMod n) := by
  have hsum : (j - i : Fin n) + i = j := sub_add_cancel j i
  have hval : (((j - i : Fin n) : ℕ) + (i : ℕ)) % n = (j : ℕ) % n := by
    rw [← Fin.val_add, hsum, Nat.mod_eq_of_lt j.isLt]
  have hz : ((((j - i : Fin n) : ℕ) + (i : ℕ) : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) :=
    (ZMod.natCast_eq_natCast_iff' _ _ n).mpr hval
  push_cast at hz
  exact eq_sub_of_add_eq hz

/-- Reindexing `unitPotentialLaplacianMatrix n (directedNGonEdges n)` along
`directedNGonEdgeEquivFin n` produces the circulant matrix `Matrix.rowCirculant
(polygonLaplacianFirstRow n)`. -/
theorem unitPotentialLaplacianMatrix_directedNGon_submatrix (n : ℕ) [NeZero n] :
    (unitPotentialLaplacianMatrix n (directedNGonEdges n)).submatrix
      (directedNGonEdgeEquivFin n) (directedNGonEdgeEquivFin n) =
      Matrix.rowCirculant (polygonLaplacianFirstRow n) := by
  ext i j
  rw [Matrix.submatrix_apply, unitPotentialLaplacianMatrix_apply, Matrix.rowCirculant_apply,
    polygonLaplacianFirstRow_apply, directedNGonEdgeEquivFin_apply_fst,
    directedNGonEdgeEquivFin_apply_fst, outDeg_directedNGonEdges, fin_natCast_zmod_sub]
  have heq : (directedNGonEdgeEquivFin n i = directedNGonEdgeEquivFin n j) ↔
      (j : ZMod n) - (i : ZMod n) = 0 := by
    constructor
    · intro h
      have hfst : (i : ZMod n) = (j : ZMod n) :=
        congrArg (fun e : ↥(directedNGonEdges n) ↦ e.1.1) h
      rw [hfst, sub_self]
    · intro h
      rw [fin_natCast_zmod_inj (sub_eq_zero.mp h).symm]
  have h0 : ((i : ZMod n) = (j : ZMod n)) ↔ (j : ZMod n) - (i : ZMod n) = 0 := by
    rw [sub_eq_zero, eq_comm]
  have h1 : ((i : ZMod n) = (j : ZMod n) + 1) ↔ (j : ZMod n) - (i : ZMod n) = -1 := by
    constructor <;> intro h <;> linear_combination -h
  have h2 : ((i : ZMod n) = (j : ZMod n) - 1) ↔ (j : ZMod n) - (i : ZMod n) = 1 := by
    constructor <;> intro h <;> linear_combination -h
  simp only [heq, h0, h1, h2]
  norm_num
  split_ifs <;> ring

private lemma hasEigenvalue_toLin'_iff_det_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' M) μ ↔ (M - μ • (1 : Matrix ι ι ℂ)).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro hμ
    obtain ⟨x, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
    refine ⟨x, hx_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.toLin'_apply,
      Module.End.mem_eigenspace_iff.mp hx_eig, sub_self]
  · rintro ⟨x, hx_ne, hx0⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hx0
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hx0, hx_ne⟩

private lemma sum_fin_ite_zmod_eq {n : ℕ} {x : ZMod n} {a : Fin n}
    (ha : (a : ZMod n) = x) (c : ℂ) (f : Fin n → ℂ) :
    (∑ k : Fin n, (if (k : ZMod n) = x then c else 0) * f k) = c * f a := by
  have hk : ∀ k : Fin n, ((k : ZMod n) = x) ↔ k = a := fun k ↦ by
    rw [← ha, fin_natCast_zmod_inj.eq_iff]
  simp [hk]

private lemma eval_circulantPoly_polygonLaplacianFirstRow {n : ℕ} [NeZero n]
    {r : ℂ} (hr : r ^ n = 1) (μ : ℂ) :
    (Matrix.circulantPoly
      (polygonLaplacianFirstRow n - μ • (Pi.single 0 1 : Fin n → ℂ))).eval r =
      2 + r + r⁻¹ - μ := by
  rw [Matrix.eval_circulantPoly]
  have hsplit : ∀ k : Fin n,
      (polygonLaplacianFirstRow n - μ • (Pi.single 0 1 : Fin n → ℂ)) k * r ^ (k : ℕ) =
      polygonLaplacianFirstRow n k * r ^ (k : ℕ) - (if k = 0 then μ else 0) := fun k ↦ by
    by_cases hk : k = 0 <;> simp [hk]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  simp_rw [polygonLaplacianFirstRow_apply, add_mul, Finset.sum_add_distrib]
  have hzero : ((0 : Fin n) : ZMod n) = 0 := by simp
  have hone : ((1 : Fin n) : ZMod n) = 1 := by
    rw [Fin.val_one', ZMod.natCast_mod, Nat.cast_one]
  have hmone : ((-1 : Fin n) : ZMod n) = -1 := by
    have h := fin_natCast_zmod_sub (1 : Fin n) (0 : Fin n)
    rwa [zero_sub, hzero, hone, zero_sub] at h
  have h1_pow : r ^ ((1 : Fin n) : ℕ) = r := by
    by_cases hn1 : n = 1
    · subst hn1
      rw [Fin.val_one', Nat.mod_self, pow_zero]
      rw [pow_one] at hr
      exact hr.symm
    · have h1lt : 1 < n := Nat.lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn1)
      rw [Fin.val_one', Nat.mod_eq_of_lt h1lt, pow_one]
  have hm1_pow : r ^ ((-1 : Fin n) : ℕ) = r⁻¹ := by
    have hmul : r ^ ((-1 : Fin n) : ℕ) * r ^ ((1 : Fin n) : ℕ) = 1 := by
      rw [← pow_add]
      have hmod : ∀ m : ℕ, r ^ (m % n) = r ^ m := fun m ↦ by
        conv_rhs => rw [← Nat.div_add_mod m n]
        rw [pow_add, pow_mul, hr, one_pow, one_mul]
      rw [← hmod, ← Fin.val_add, neg_add_cancel, Fin.val_zero, pow_zero]
    rw [h1_pow] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  rw [sum_fin_ite_zmod_eq hzero, sum_fin_ite_zmod_eq hone, sum_fin_ite_zmod_eq hmone,
    Fin.val_zero, pow_zero, mul_one, one_mul, h1_pow, one_mul, hm1_pow]

private lemma two_add_exp_add_exp_inv {n : ℕ} (j : Fin n) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    2 + (ω ^ (j : ℕ)) + (ω ^ (j : ℕ))⁻¹ =
      ((2 + 2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
  dsimp only
  set θ : ℝ := 2 * Real.pi * (j : ℝ) / (n : ℝ)
  have hpow : Complex.exp (2 * Real.pi * Complex.I / n) ^ (j : ℕ) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; dsimp only [θ]; push_cast; ring
  have hinv : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hcos : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * Complex.cos (θ : ℂ) := by
    rw [Complex.cos]; ring
  rw [hpow, hinv, add_assoc, hcos, ← Complex.ofReal_cos]
  push_cast
  ring

private lemma unitPotentialLaplacian_directedNGon_pow_eigenvector {n : ℕ} [NeZero n]
    {r : ℂ} (hr : r ^ n = 1) :
    let ξ : EdgeModule (ZMod n) (directedNGonEdges n) :=
      ⟨fun e ↦ r ^ (((directedNGonEdgeEquivFin n).symm e : Fin n) : ℕ)⟩
    ξ ≠ 0 ∧ unitPotentialLaplacian n (directedNGonEdges n) ξ = (2 + r + r⁻¹) • ξ := by
  dsimp only
  let ξ : EdgeModule (ZMod n) (directedNGonEdges n) :=
    ⟨fun e ↦ r ^ (((directedNGonEdgeEquivFin n).symm e : Fin n) : ℕ)⟩
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    have hk := congrArg (fun η : EdgeModule (ZMod n) (directedNGonEdges n) ↦
      η (directedNGonEdgeEquivFin n 0)) h0
    simp [ξ] at hk
  refine ⟨hξ_ne, ?_⟩
  apply EdgeModule.ext_apply
  intro e
  rw [unitPotentialLaplacian_apply_eq_mulVec, EdgeModule.smul_complex_apply]
  let i : Fin n := (directedNGonEdgeEquivFin n).symm e
  have hei : e = directedNGonEdgeEquivFin n i :=
    ((directedNGonEdgeEquivFin n).apply_symm_apply e).symm
  have hmul : (unitPotentialLaplacianMatrix n (directedNGonEdges n) *ᵥ ⇑ξ) e =
      (Matrix.rowCirculant (polygonLaplacianFirstRow n) *ᵥ
        fun k : Fin n ↦ r ^ (k : ℕ)) i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← (directedNGonEdgeEquivFin n).sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i k)
      (unitPotentialLaplacianMatrix_directedNGon_submatrix n)
    rw [Matrix.submatrix_apply, ← hei] at hsub
    rw [hsub]
    simp [ξ]
  rw [hmul, Matrix.rowCirculant_mulVec_pow hr (polygonLaplacianFirstRow n)]
  have heval : (Matrix.circulantPoly (polygonLaplacianFirstRow n)).eval r = 2 + r + r⁻¹ := by
    have h0 := eval_circulantPoly_polygonLaplacianFirstRow hr 0
    simpa only [sub_zero, zero_smul] using h0
  rw [heval]
  rfl

/-- Explicit Vandermonde eigenvector formula for `unitPotentialLaplacian` on the directed `n`-gon
via `Matrix.rowCirculant_mulVec_pow`: for every `j : Fin n`, the vector `(ω ^ (j * k))_k` with
`ω = exp(2πi / n)` has eigenvalue `2 + 2 cos(2πj / n)`. -/
theorem unitPotentialLaplacian_directedNGon_eigenvector (n : ℕ) [NeZero n] (j : Fin n) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    let r : ℂ := ω ^ (j : ℕ)
    let ξ : EdgeModule (ZMod n) (directedNGonEdges n) :=
      ⟨fun e ↦ r ^ (((directedNGonEdgeEquivFin n).symm e : Fin n) : ℕ)⟩
    ξ ≠ 0 ∧
      unitPotentialLaplacian n (directedNGonEdges n) ξ =
        ((2 + 2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) : ℝ) : ℂ) • ξ := by
  dsimp only
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hr : (ω ^ (j : ℕ)) ^ n = 1 := by
    rw [← pow_mul, mul_comm (j : ℕ) n, pow_mul, hω.pow_eq_one, one_pow]
  have h := unitPotentialLaplacian_directedNGon_pow_eigenvector hr
  rw [two_add_exp_add_exp_inv j] at h
  exact h

/-- `\label{regulargon}` (complete spectrum): for `[NeZero n]`, `μ : ℂ` is an eigenvalue of
`unitPotentialLaplacian n (directedNGonEdges n)` if and only if
`μ = 2 + 2 cos(2πj / n)` for some `j : Fin n`. -/
theorem hasEigenvalue_unitPotentialLaplacian_directedNGon_iff (n : ℕ) [NeZero n] (μ : ℂ) :
    Module.End.HasEigenvalue (unitPotentialLaplacian n (directedNGonEdges n)) μ ↔
      ∃ j : Fin n,
        μ = ((2 + 2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
  rw [hasEigenvalue_unitPotentialLaplacian_iff_matrix, hasEigenvalue_toLin'_iff_det_sub_smul]
  have hsub_eq :
      (unitPotentialLaplacianMatrix n (directedNGonEdges n) - μ • 1).submatrix
        (directedNGonEdgeEquivFin n) (directedNGonEdgeEquivFin n) =
      Matrix.rowCirculant (polygonLaplacianFirstRow n - μ • (Pi.single 0 1 : Fin n → ℂ)) := by
    ext i j
    have hsub := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j)
      (unitPotentialLaplacianMatrix_directedNGon_submatrix n)
    rw [Matrix.submatrix_apply] at hsub
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Equiv.apply_eq_iff_eq, hsub, Matrix.rowCirculant_sub,
      Matrix.rowCirculant_smul, Matrix.rowCirculant_single_one]
  have hdet_sub :
      (unitPotentialLaplacianMatrix n (directedNGonEdges n) - μ • 1).det =
      (Matrix.rowCirculant
        (polygonLaplacianFirstRow n - μ • (Pi.single 0 1 : Fin n → ℂ))).det := by
    rw [← Matrix.det_submatrix_equiv_self (directedNGonEdgeEquivFin n), hsub_eq]
  rw [hdet_sub]
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  rw [Matrix.det_rowCirculant_eq_prod_eval hω, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  have hr : ∀ j : Fin n, (ω ^ (j : ℕ)) ^ n = 1 := fun j ↦ by
    rw [← pow_mul, mul_comm (j : ℕ) n, pow_mul, hω.pow_eq_one, one_pow]
  constructor
  · rintro ⟨j, hj⟩
    rw [eval_circulantPoly_polygonLaplacianFirstRow (hr j) μ,
      two_add_exp_add_exp_inv j, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, by
      rw [eval_circulantPoly_polygonLaplacianFirstRow (hr j), two_add_exp_add_exp_inv j,
        sub_self]⟩

/-- `\label{regulargon}` (characteristic polynomial with multiplicities): for `[NeZero n]`,
the characteristic polynomial of `unitPotentialLaplacian n (directedNGonEdges n)` splits as
`∏ j : Fin n, (X - C (2 + 2 cos(2πj / n)))`. -/
theorem charpoly_unitPotentialLaplacian_directedNGon (n : ℕ) [NeZero n] :
    (unitPotentialLaplacian n (directedNGonEdges n)).charpoly =
      ∏ j : Fin n,
        (Polynomial.X -
          Polynomial.C ((2 + 2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) : ℝ) : ℂ)) := by
  apply Polynomial.funext
  intro μ
  rw [LinearMap.eval_charpoly,
    ← LinearMap.det_toMatrix (edgeBasis (ZMod n) (directedNGonEdges n)), map_sub,
    Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.toMatrix_one,
    ← unitPotentialLaplacianMatrix_def]
  have hsub_eq :
      (μ • 1 - unitPotentialLaplacianMatrix n (directedNGonEdges n)).submatrix
        (directedNGonEdgeEquivFin n) (directedNGonEdgeEquivFin n) =
      (-1 : ℂ) • Matrix.rowCirculant
        (polygonLaplacianFirstRow n - μ • (Pi.single 0 1 : Fin n → ℂ)) := by
    ext i j
    have hsub := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j)
      (unitPotentialLaplacianMatrix_directedNGon_submatrix n)
    rw [Matrix.submatrix_apply] at hsub
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Equiv.apply_eq_iff_eq, hsub, Matrix.rowCirculant_sub,
      Matrix.rowCirculant_smul, Matrix.rowCirculant_single_one]
    ring
  rw [← Matrix.det_submatrix_equiv_self (directedNGonEdgeEquivFin n), hsub_eq,
    Matrix.det_smul, Fintype.card_fin]
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hr : ∀ j : Fin n, (ω ^ (j : ℕ)) ^ n = 1 := fun j ↦ by
    rw [← pow_mul, mul_comm (j : ℕ) n, pow_mul, hω.pow_eq_one, one_pow]
  have hneg_pow : (-1 : ℂ) ^ n = ∏ _ : Fin n, (-1 : ℂ) := by simp
  rw [Matrix.det_rowCirculant_eq_prod_eval hω, hneg_pow, ← Finset.prod_mul_distrib,
    Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [eval_circulantPoly_polygonLaplacianFirstRow (hr j) μ, two_add_exp_add_exp_inv j,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Every eigenvalue of the directed `n`-gon lies in `[0, 4]`. -/
theorem eigenvalue_unitPotentialLaplacian_directedNGon_mem_Icc {n : ℕ} [NeZero n] {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (unitPotentialLaplacian n (directedNGonEdges n)) μ) :
    μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ 4 := by
  have h := eigenvalue_unitPotentialLaplacian_mem_Icc_of_isOutRegular
    (isOutRegular_directedNGonEdges n) hμ
  norm_num at h ⊢
  exact h

/-- `4` is always an eigenvalue of `unitPotentialLaplacian n (directedNGonEdges n)` for
`[NeZero n]`. -/
theorem hasEigenvalue_unitPotentialLaplacian_directedNGon_four (n : ℕ) [NeZero n] :
    Module.End.HasEigenvalue (unitPotentialLaplacian n (directedNGonEdges n)) 4 := by
  have h := hasEigenvalue_unitPotentialLaplacian_sq_of_isOutRegular (n := n) (d := 1) le_rfl
    (isOutRegular_directedNGonEdges n)
  norm_num at h
  exact h

/-- Explicit alternating eigenvector `(1, -1, 1, -1, ...)` for eigenvalue `0` of the directed
`n`-gon when `Even n`. -/
theorem unitPotentialLaplacian_directedNGon_alternating_eigenvector {n : ℕ} [NeZero n]
    (hn : Even n) :
    let ξ : EdgeModule (ZMod n) (directedNGonEdges n) :=
      ⟨fun e ↦ (-1 : ℂ) ^ (((directedNGonEdgeEquivFin n).symm e : Fin n) : ℕ)⟩
    ξ ≠ 0 ∧ unitPotentialLaplacian n (directedNGonEdges n) ξ = 0 := by
  have h := unitPotentialLaplacian_directedNGon_pow_eigenvector (n := n) hn.neg_one_pow
  dsimp only at h ⊢
  rw [show (2 : ℂ) + (-1 : ℂ) + (-1 : ℂ)⁻¹ = 0 by norm_num, zero_smul] at h
  exact h

/-- `\label{regulargon}` (zero eigenvalue parity): `0` is an eigenvalue of
`unitPotentialLaplacian n (directedNGonEdges n)` if and only if `Even n`. -/
theorem hasEigenvalue_unitPotentialLaplacian_directedNGon_zero_iff (n : ℕ) [NeZero n] :
    Module.End.HasEigenvalue (unitPotentialLaplacian n (directedNGonEdges n)) 0 ↔ Even n := by
  constructor
  · intro h0
    rw [hasEigenvalue_unitPotentialLaplacian_directedNGon_iff] at h0
    obtain ⟨j, hj⟩ := h0
    have hcos : Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) = -1 := by
      have hre := congrArg Complex.re hj.symm
      rw [Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    have hcos1 : Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ) - Real.pi) = 1 := by
      rw [Real.cos_sub_pi, hcos, neg_neg]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hj_lt : (j : ℝ) < n := Nat.cast_lt.mpr j.isLt
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul_pi : (2 * (j : ℝ) / (n : ℝ)) * Real.pi = (2 * (k : ℝ) + 1) * Real.pi := by
      have hsep : 2 * Real.pi * (j : ℝ) / (n : ℝ) = (2 * (j : ℝ) / (n : ℝ)) * Real.pi := by
        ring
      linarith
    have hdiv : 2 * (j : ℝ) / (n : ℝ) = 2 * (k : ℝ) + 1 := mul_right_cancel₀ hpi hmul_pi
    have h2j : 2 * (j : ℝ) = (2 * (k : ℝ) + 1) * (n : ℝ) := (div_eq_iff hn_pos.ne').mp hdiv
    have h2k_nonneg : 0 ≤ 2 * (k : ℝ) + 1 := by
      have h0le : 0 ≤ (2 * (k : ℝ) + 1) * (n : ℝ) := by rw [← h2j]; positivity
      exact nonneg_of_mul_nonneg_left h0le hn_pos
    have h2k_lt : 2 * (k : ℝ) + 1 < 2 := by
      have hlt : (2 * (k : ℝ) + 1) * (n : ℝ) < 2 * (n : ℝ) := by rw [← h2j]; linarith
      exact lt_of_mul_lt_mul_right hlt hn_pos.le
    have hk0 : k = 0 := by
      have hk_gt : (-1 : ℝ) < k := by linarith
      have hk_lt : (k : ℝ) < 1 := by linarith
      have hk_gt_int : (-1 : ℤ) < k := Int.cast_lt.mp (by push_cast; exact hk_gt)
      have hk_lt_int : k < 1 := Int.cast_lt.mp (by push_cast; exact hk_lt)
      omega
    rw [hk0, Int.cast_zero, mul_zero, zero_add, one_mul] at h2j
    have hnat : 2 * (j : ℕ) = n := by exact_mod_cast h2j
    exact ⟨j, by omega⟩
  · intro hn
    obtain ⟨hξ_ne, hξ_zero⟩ := unitPotentialLaplacian_directedNGon_alternating_eigenvector hn
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, hξ_ne⟩
    rw [hξ_zero, zero_smul]

/-- `\label{regulargon}` (invertibility parity): `unitPotentialLaplacian n (directedNGonEdges n)`
is invertible (`IsUnit`) if and only if `Odd n`. -/
theorem isUnit_unitPotentialLaplacian_directedNGon_iff (n : ℕ) [NeZero n] :
    IsUnit (unitPotentialLaplacian n (directedNGonEdges n)) ↔ Odd n := by
  have hunit : IsUnit (unitPotentialLaplacian n (directedNGonEdges n)) ↔
      ¬ Module.End.HasEigenvalue (unitPotentialLaplacian n (directedNGonEdges n)) 0 := by
    rw [Module.End.isUnit_iff]
    refine ⟨fun hbij h0 ↦ ?_, fun hne ↦ ?_⟩
    · obtain ⟨ξ, hξ_eig, hξ_ne⟩ := h0.exists_hasEigenvector
      have hξ_zero : unitPotentialLaplacian n (directedNGonEdges n) ξ = 0 := by
        simpa using Module.End.mem_eigenspace_iff.mp hξ_eig
      exact hξ_ne (hbij.1 (by rw [hξ_zero, map_zero]))
    · have hinj : Function.Injective (unitPotentialLaplacian n (directedNGonEdges n)) :=
        (injective_iff_map_eq_zero _).mpr fun ξ hξ ↦ by
          by_contra hξ_ne
          exact hne (Module.End.hasEigenvalue_of_hasEigenvector
            ⟨Module.End.mem_eigenspace_iff.mpr (by rw [hξ, zero_smul]), hξ_ne⟩)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [hunit, hasEigenvalue_unitPotentialLaplacian_directedNGon_zero_iff, Nat.not_even_iff_odd]

/-- Non-vacuity check on `n = 3` (`Odd 3`): `unitPotentialLaplacian` on the directed `3`-gon is
`1`-out-regular, invertible, does not have `0` as an eigenvalue, and has eigenvalues `4` and
`1`. -/
theorem directedNGon_three_nonvacuity :
    IsOutRegular 3 (directedNGonEdges 3) 1 ∧
      IsUnit (unitPotentialLaplacian 3 (directedNGonEdges 3)) ∧
      ¬ Module.End.HasEigenvalue (unitPotentialLaplacian 3 (directedNGonEdges 3)) 0 ∧
      Module.End.HasEigenvalue (unitPotentialLaplacian 3 (directedNGonEdges 3)) 4 ∧
      Module.End.HasEigenvalue (unitPotentialLaplacian 3 (directedNGonEdges 3)) 1 := by
  refine ⟨isOutRegular_directedNGonEdges 3,
    (isUnit_unitPotentialLaplacian_directedNGon_iff 3).mpr (by decide),
    fun h ↦ (by decide : ¬ Even 3)
      ((hasEigenvalue_unitPotentialLaplacian_directedNGon_zero_iff 3).mp h),
    hasEigenvalue_unitPotentialLaplacian_directedNGon_four 3, ?_⟩
  rw [hasEigenvalue_unitPotentialLaplacian_directedNGon_iff]
  refine ⟨1, ?_⟩
  simp only [Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat]
  rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  norm_num

/-- Non-vacuity check on `n = 4` (`Even 4`): `unitPotentialLaplacian` on the directed `4`-gon is
`1`-out-regular, not invertible, and has eigenvalues `0`, `2`, and `4`. -/
theorem directedNGon_four_nonvacuity :
    IsOutRegular 4 (directedNGonEdges 4) 1 ∧
      ¬ IsUnit (unitPotentialLaplacian 4 (directedNGonEdges 4)) ∧
      Module.End.HasEigenvalue (unitPotentialLaplacian 4 (directedNGonEdges 4)) 0 ∧
      Module.End.HasEigenvalue (unitPotentialLaplacian 4 (directedNGonEdges 4)) 2 ∧
      Module.End.HasEigenvalue (unitPotentialLaplacian 4 (directedNGonEdges 4)) 4 := by
  refine ⟨isOutRegular_directedNGonEdges 4,
    fun h ↦ (by decide : ¬ Odd 4)
      ((isUnit_unitPotentialLaplacian_directedNGon_iff 4).mp h),
    (hasEigenvalue_unitPotentialLaplacian_directedNGon_zero_iff 4).mpr (by decide), ?_,
    hasEigenvalue_unitPotentialLaplacian_directedNGon_four 4⟩
  rw [hasEigenvalue_unitPotentialLaplacian_directedNGon_iff]
  refine ⟨1, ?_⟩
  simp only [Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat]
  rw [show (2 : ℝ) * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  norm_num

end

end Papers.arxiv_2407_11400
