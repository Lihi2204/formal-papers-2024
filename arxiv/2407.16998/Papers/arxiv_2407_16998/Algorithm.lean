module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard Heaton, "Proximal Projection Method
   for Stable Linearly Constrained Optimization", arXiv:2407.16998,
   https://arxiv.org/abs/2407.16998. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.DouglasRachford
public import Papers.arxiv_2407_16998.Projection

import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
import PaperLib.Optimization.VariationalAnalysis.RelativeInteriorSubdiff
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Proximal Projection Algorithm, Douglas–Rachford Identification, and Convergence

Formalization of Section 2 (Algorithms 1 and 2, iteration (11), and Theorem 1) and Appendix A
(proof of Theorem 1 via Fenchel–Rockafellar optimality and Douglas–Rachford splitting) from Howard
Heaton, *Proximal Projection Method for Stable Linearly Constrained Optimization*
(`arXiv:2407.16998v2`), together with non-vacuity and Condition `(C4)` sharpness witnesses,
under standard Lean axioms.

## Main declarations

- **Algorithm 2 and iteration (11)**: `ppStepX`, `ppStepX_def`, `ppStepX_eq_projConstraint`,
  `ppStepZ`, `ppStepZ_def`, `ppIterZ`, `ppIterZ_def`, `ppIterZ_zero`, `ppIterZ_succ`,
  `ppIterX`, `ppIterX_def`, `ppIterX_eq_projConstraint`.
- **Algorithm 1 (`ε = 0` specialization)**: `ppStepXZero`, `ppStepXZero_def`,
  `ppStepXZero_eq_ppStepX`, `ppZeroIterZ`, `ppZeroIterZ_def`, `ppZeroIterZ_zero`,
  `ppZeroIterZ_succ`, `ppZeroIterX`, `ppZeroIterX_def`, `ppZeroIterZ_eq_ppIterZ`,
  `ppZeroIterX_eq_ppIterX`.
- **Douglas–Rachford splitting identification**: `objSubdiff`, `objSubdiff_def`,
  `mem_objSubdiff_iff`, `constrSubdiff`, `constrSubdiff_def`, `mem_constrSubdiff_iff`,
  `isMaximalMonotone_objSubdiff`, `isMaximalMonotone_constrSubdiff`,
  `resolvent_objSubdiff_eq_proxOp`, `resolvent_constrSubdiff_eq_projConstraint`,
  `ppStepZ_eq_drOperator`, `ppIterZ_eq_iterate_drOperator`.
- **Optimality and solution existence**: `isProblemMinimizer_iff_zero_mem_opAdd_subdiff`,
  `exists_isProblemMinimizer`, `nonempty_fixedPoints_drOperator`.
- **Main convergence theorem**: `ppIter_feasible`, `tendsto_ppIterZ_and_ppIterX`,
  `tendsto_ppZeroIterZ_and_ppZeroIterX`.
- **Non-vacuity and sharpness witnesses**: `exists_nontrivial_ppIter_convergence_witness`,
  `exists_counterexample_not_condC4_divergent`.

## Source correspondence

- `main-v2.tex`:
  - Section 2: `ppStepXZero`, `ppStepXZero_eq_ppStepX`,
    `ppZeroIterZ`, `ppZeroIterX`, `ppZeroIterZ_eq_ppIterZ`, `ppZeroIterX_eq_ppIterX`.
  - Section 2: `ppStepX`,
    `ppStepX_eq_projConstraint`, `ppStepZ`, `ppIterZ`, `ppIterX`, `ppIterX_eq_projConstraint`.
  - Section 2 & Appendix A:
    `objSubdiff`, `constrSubdiff`, `isMaximalMonotone_objSubdiff`,
    `isMaximalMonotone_constrSubdiff`, `resolvent_objSubdiff_eq_proxOp`,
    `resolvent_constrSubdiff_eq_projConstraint`, `ppStepZ_eq_drOperator`,
    `ppIterZ_eq_iterate_drOperator`, `isProblemMinimizer_iff_zero_mem_opAdd_subdiff`,
    `exists_isProblemMinimizer`, `nonempty_fixedPoints_drOperator`, `ppIter_feasible`,
    `tendsto_ppIterZ_and_ppIterX`, `tendsto_ppZeroIterZ_and_ppZeroIterX`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2407_16998

/-! ### Section 2: Algorithm 2 (`ε ≥ 0`) and Iteration (11) -/

section AlgorithmTwo

/-- One primal projection step of Algorithm 2 (Proximal Projection): returns `z` when
`‖A z - b‖ ≤ ε`, and `z - Aᵀ (A Aᵀ + ε τ_z I)⁻¹ (A z - b)` otherwise. -/
noncomputable def ppStepX {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if ‖A.toEuclideanLin z - b‖ ≤ ε then z
  else z - Aᵀ.toEuclideanLin
    ((gramShiftMat A ε (tauParam A b ε z))⁻¹.toEuclideanLin (A.toEuclideanLin z - b))

/-- Definitional unfolding of `ppStepX`. -/
theorem ppStepX_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ppStepX A b ε z =
      if ‖A.toEuclideanLin z - b‖ ≤ ε then z
      else z - Aᵀ.toEuclideanLin
        ((gramShiftMat A ε (tauParam A b ε z))⁻¹.toEuclideanLin
          (A.toEuclideanLin z - b)) := rfl

/-- Under `0 ≤ ε`, `(C2)`, and `(C3)`, the closed-form step `ppStepX A b ε z` coincides with
the Euclidean projection `projConstraint A b ε z`. -/
theorem ppStepX_eq_projConstraint {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} (hε : 0 ≤ ε) (hC2 : CondC2 A ε)
    (hC3 : CondC3 A b ε) (z : EuclideanSpace ℝ (Fin n)) :
    ppStepX A b ε z = projConstraint A b ε z :=
  (projConstraint_eq A b ε z hε hC2 hC3).symm

/-- One full auxiliary update step `z ↦ z + prox_{α f}(2 x - z) - x` of Algorithm 2, where
`x = ppStepX A b ε z`. -/
noncomputable def ppStepZ {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ε α : ℝ) (hα : 0 < α)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let x := ppStepX A b ε z
  z + proxOp f α hα ((2 : ℝ) • x - z) - x

/-- Definitional unfolding of `ppStepZ`. -/
theorem ppStepZ_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ε α : ℝ) (hα : 0 < α)
    (z : EuclideanSpace ℝ (Fin n)) :
    ppStepZ f A b ε α hα z =
      z + proxOp f α hα ((2 : ℝ) • ppStepX A b ε z - z) - ppStepX A b ε z := rfl

/-- Auxiliary sequence `{z^k}` generated by Algorithm 2 (Proximal Projection). -/
noncomputable def ppIterZ {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ε α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => z₀
  | k + 1 => ppStepZ f A b ε α hα (ppIterZ f A b ε α hα z₀ k)

/-- Definitional unfolding of `ppIterZ`. -/
theorem ppIterZ_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ε α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ, ppIterZ f A b ε α hα z₀ k =
      match k with
      | 0 => z₀
      | j + 1 => ppStepZ f A b ε α hα (ppIterZ f A b ε α hα z₀ j)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial iterate `ppIterZ f A b ε α hα z₀ 0 = z₀`. -/
@[simp, grind =]
theorem ppIterZ_zero {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ε α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) :
    ppIterZ f A b ε α hα z₀ 0 = z₀ := rfl

/-- Recursive step `ppIterZ f A b ε α hα z₀ (k + 1) = ppStepZ f A b ε α hα (ppIterZ ... k)`. -/
@[simp, grind =]
theorem ppIterZ_succ {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ε α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ppIterZ f A b ε α hα z₀ (k + 1) =
      ppStepZ f A b ε α hα (ppIterZ f A b ε α hα z₀ k) := rfl

/-- Primal sequence `{x^k}` generated by Algorithm 2 (Proximal Projection). -/
noncomputable def ppIterX {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ε α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ppStepX A b ε (ppIterZ f A b ε α hα z₀ k)

/-- Definitional unfolding of `ppIterX`. -/
theorem ppIterX_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ε α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ppIterX f A b ε α hα z₀ k = ppStepX A b ε (ppIterZ f A b ε α hα z₀ k) := rfl

/-- Under `0 ≤ ε`, `(C2)`, and `(C3)`, each primal iterate `ppIterX ... k` equals the
Euclidean projection `projConstraint A b ε (ppIterZ ... k)`. -/
theorem ppIterX_eq_projConstraint {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ε α : ℝ}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ppIterX f A b ε α hα z₀ k = projConstraint A b ε (ppIterZ f A b ε α hα z₀ k) :=
  ppStepX_eq_projConstraint hε hC2 hC3 (ppIterZ f A b ε α hα z₀ k)

end AlgorithmTwo

/-! ### Section 2: Algorithm 1 (`ε = 0` Specialization) -/

section AlgorithmOne

/-- One primal projection step of Algorithm 1 (Proximal Projection for `ε = 0`):
`z ↦ z - Aᵀ (A Aᵀ)⁻¹ (A z - b)`. -/
noncomputable def ppStepXZero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  z - Aᵀ.toEuclideanLin ((A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin z - b))

/-- Definitional unfolding of `ppStepXZero`. -/
theorem ppStepXZero_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    ppStepXZero A b z =
      z - Aᵀ.toEuclideanLin ((A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin z - b)) := rfl

/-- Agreement of the `ε = 0` primal step `ppStepXZero A b z` with `ppStepX A b 0 z`. -/
theorem ppStepXZero_eq_ppStepX {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    ppStepXZero A b z = ppStepX A b 0 z := by
  rw [ppStepXZero_def, ppStepX_def]
  split_ifs with hz
  · have hnorm0 : ‖A.toEuclideanLin z - b‖ = 0 := le_antisymm hz (norm_nonneg _)
    have hsub0 : A.toEuclideanLin z - b = 0 := norm_eq_zero.1 hnorm0
    rw [hsub0, map_zero, map_zero, sub_zero]
  · have hgram : gramShiftMat A 0 (tauParam A b 0 z) = A * Aᵀ := by
      rw [gramShiftMat_def, zero_mul, zero_smul, add_zero]
    rw [hgram]

/-- Auxiliary sequence `{z^k}` generated by Algorithm 1 (`ε = 0`). -/
noncomputable def ppZeroIterZ {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => z₀
  | k + 1 =>
      let zk := ppZeroIterZ f A b α hα z₀ k
      let xk := ppStepXZero A b zk
      zk + proxOp f α hα ((2 : ℝ) • xk - zk) - xk

/-- Definitional unfolding of `ppZeroIterZ`. -/
theorem ppZeroIterZ_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ, ppZeroIterZ f A b α hα z₀ k =
      match k with
      | 0 => z₀
      | j + 1 =>
          let zj := ppZeroIterZ f A b α hα z₀ j
          let xj := ppStepXZero A b zj
          zj + proxOp f α hα ((2 : ℝ) • xj - zj) - xj
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial iterate `ppZeroIterZ f A b α hα z₀ 0 = z₀`. -/
@[simp, grind =]
theorem ppZeroIterZ_zero {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) :
    ppZeroIterZ f A b α hα z₀ 0 = z₀ := rfl

/-- Recursive step for `ppZeroIterZ`. -/
@[simp, grind =]
theorem ppZeroIterZ_succ {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ppZeroIterZ f A b α hα z₀ (k + 1) =
      let zk := ppZeroIterZ f A b α hα z₀ k
      let xk := ppStepXZero A b zk
      zk + proxOp f α hα ((2 : ℝ) • xk - zk) - xk := rfl

/-- Primal sequence `{x^k}` generated by Algorithm 1 (`ε = 0`). -/
noncomputable def ppZeroIterX {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ppStepXZero A b (ppZeroIterZ f A b α hα z₀ k)

/-- Definitional unfolding of `ppZeroIterX`. -/
theorem ppZeroIterX_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ppZeroIterX f A b α hα z₀ k = ppStepXZero A b (ppZeroIterZ f A b α hα z₀ k) := rfl

/-- Equivalence of the Algorithm 1 auxiliary sequence `ppZeroIterZ` with `ppIterZ` at `ε = 0`. -/
theorem ppZeroIterZ_eq_ppIterZ {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ppZeroIterZ f A b α hα z₀ k = ppIterZ f A b 0 α hα z₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [ppZeroIterZ_succ, ppIterZ_succ, ppStepZ_def, ih]
      dsimp only
      rw [ppStepXZero_eq_ppStepX]

/-- Equivalence of the Algorithm 1 primal sequence `ppZeroIterX` with `ppIterX` at `ε = 0`. -/
theorem ppZeroIterX_eq_ppIterX {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ppZeroIterX f A b α hα z₀ k = ppIterX f A b 0 α hα z₀ k := by
  rw [ppZeroIterX_def, ppIterX_def, ppZeroIterZ_eq_ppIterZ, ppStepXZero_eq_ppStepX]

end AlgorithmOne

/-! ### Appendix A: Subdifferential Operators and Douglas–Rachford Identification -/

section DouglasRachfordIdentification

/-- Convex subdifferential operator $\partial f$ of the objective `f` on $\mathbb{R}^n$. -/
noncomputable def objSubdiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f

/-- Definitional unfolding of `objSubdiff`. -/
theorem objSubdiff_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    objSubdiff f = TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f := rfl

/-- Membership characterization for `objSubdiff`. -/
@[simp, grind =]
theorem mem_objSubdiff_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x u : EuclideanSpace ℝ (Fin n)} :
    u ∈ objSubdiff f x ↔
      u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x := Iff.rfl

/-- Normal-cone subdifferential operator $\partial \delta_{\mathcal{C}}$ of the constraint set
$\mathcal{C} = \{x \mid \|Ax - b\| \le \varepsilon\}$ on $\mathbb{R}^n$. -/
noncomputable def constrSubdiff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
    (VariationalAnalysis.charIndicator (constraintSet A b ε))

/-- Definitional unfolding of `constrSubdiff`. -/
theorem constrSubdiff_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    constrSubdiff A b ε =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (VariationalAnalysis.charIndicator (constraintSet A b ε)) := rfl

/-- Membership characterization for `constrSubdiff`. -/
@[simp, grind =]
theorem mem_constrSubdiff_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x u : EuclideanSpace ℝ (Fin n)} :
    u ∈ constrSubdiff A b ε x ↔
      x ∈ constraintSet A b ε ∧ ∀ z ∈ constraintSet A b ε, ⟪z - x, u⟫_ℝ ≤ 0 := by
  rw [constrSubdiff_def, VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  simp only [innerₗ_apply_apply]

/-- Under Condition `(C1)`, the objective subdifferential `objSubdiff f` is maximally monotone. -/
theorem isMaximalMonotone_objSubdiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hC1 : CondC1 f) :
    MonotoneOperator.IsMaximalMonotone (objSubdiff f) :=
  MonotoneOperator.isMaximalMonotone_subdifferential hC1.2.2 hC1.2.1 hC1.1

private lemma isProperPotential_charIndicator_constraintSet {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ}
    (hne : (constraintSet A b ε).Nonempty) :
    VariationalAnalysis.IsProperPotential
      (VariationalAnalysis.charIndicator (constraintSet A b ε)) :=
  ⟨VariationalAnalysis.charIndicator_ne_bot _, let ⟨z₀, hz₀⟩ := hne; ⟨z₀, by simp [hz₀]⟩⟩

/-- When `constraintSet A b ε` is nonempty, the normal-cone operator `constrSubdiff A b ε` is
maximally monotone. -/
theorem isMaximalMonotone_constrSubdiff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} (hne : (constraintSet A b ε).Nonempty) :
    MonotoneOperator.IsMaximalMonotone (constrSubdiff A b ε) :=
  MonotoneOperator.isMaximalMonotone_subdifferential
    (isProperPotential_charIndicator_constraintSet hne)
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (convex_constraintSet A b ε))
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 (isClosed_constraintSet A b ε))

/-- Under Condition `(C1)` and `0 < α`, the resolvent of `objSubdiff f` equals `proxOp f α hα`. -/
theorem resolvent_objSubdiff_eq_proxOp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hC1 : CondC1 f) {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ (Fin n)) :
    MonotoneOperator.resolvent (objSubdiff f) α x = proxOp f α hα x :=
  MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos
    hC1.2.2 hC1.2.1 hC1.1 hα x

/-- When `constraintSet A b ε` is nonempty and `0 < α`, the resolvent of `constrSubdiff A b ε`
equals `projConstraint A b ε`. -/
theorem resolvent_constrSubdiff_eq_projConstraint {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} (hne : (constraintSet A b ε).Nonempty)
    {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ (Fin n)) :
    MonotoneOperator.resolvent (constrSubdiff A b ε) α x = projConstraint A b ε x := by
  rw [constrSubdiff_def, MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos
    (isProperPotential_charIndicator_constraintSet hne)
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (convex_constraintSet A b ε))
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 (isClosed_constraintSet A b ε))
    hα x]
  exact proxOp_charIndicator_eq_projConstraint A b ε hne α hα x

/-- Under `(C1)`, `0 ≤ ε`, `(C2)`, `(C3)`, and `0 < α`, one auxiliary step `ppStepZ` coincides
with the Douglas–Rachford operator `drOperator (objSubdiff f) (constrSubdiff A b ε) α 1`. -/
theorem ppStepZ_eq_drOperator {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ε α : ℝ}
    (hC1 : CondC1 f) (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε) (hα : 0 < α)
    (z : EuclideanSpace ℝ (Fin n)) :
    ppStepZ f A b ε α hα z =
      MonotoneOperator.drOperator (objSubdiff f) (constrSubdiff A b ε) α 1 z := by
  have hne : (constraintSet A b ε).Nonempty := nonempty_constraintSet_of_condC3 hε hC3
  rw [ppStepZ_def, MonotoneOperator.drOperator_eq_add_smul_sub, one_smul,
    ppStepX_eq_projConstraint hε hC2 hC3 z,
    resolvent_constrSubdiff_eq_projConstraint hne hα z,
    resolvent_objSubdiff_eq_proxOp hC1 hα, add_sub_assoc]

/-- Under `(C1)`, `0 ≤ ε`, `(C2)`, `(C3)`, and `0 < α`, the auxiliary sequence `ppIterZ` equals
the iterate sequence of `drOperator (objSubdiff f) (constrSubdiff A b ε) α 1`. -/
theorem ppIterZ_eq_iterate_drOperator {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ε α : ℝ}
    (hC1 : CondC1 f) (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ppIterZ f A b ε α hα z₀ k =
      (MonotoneOperator.drOperator (objSubdiff f) (constrSubdiff A b ε) α 1)^[k] z₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [ppIterZ_succ, ih, Function.iterate_succ_apply',
        ppStepZ_eq_drOperator hC1 hε hC2 hC3 hα]

end DouglasRachfordIdentification

/-! ### Appendix A: Optimality Characterization and Solution Existence -/

section OptimalityAndExistence

private lemma exists_mem_intrinsicInterior_inter_of_condC5 {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} (hε : 0 ≤ ε) (hC5 : CondC5 f A b ε) :
    (intrinsicInterior ℝ {z | f z ≠ ⊤} ∩ intrinsicInterior ℝ (constraintSet A b ε)).Nonempty := by
  obtain ⟨y, hy_dom, hy0, hypos⟩ := hC5
  refine ⟨y, hy_dom, ?_⟩
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have hy_eq : A.toEuclideanLin y = b := hy0 rfl
    let Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
      AffineSubspace.mk' y (LinearMap.ker A.toEuclideanLin)
    have hCQ : constraintSet A b 0 = (Q : Set (EuclideanSpace ℝ (Fin n))) := by
      ext z
      rw [mem_constraintSet_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        LinearMap.mem_ker, map_sub, hy_eq, sub_eq_zero]
      exact ⟨fun h ↦ sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h (norm_nonneg _))),
        fun h ↦ by rw [h, sub_self, norm_zero]⟩
    rw [hCQ, TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ (Q : Set (EuclideanSpace ℝ (Fin n)))
        (AffineSubspace.self_mem_mk' y _),
      Eventually.of_forall fun w hw ↦ affineSpan_le.2 Subset.rfl hw⟩
  · have hy_lt : ‖A.toEuclideanLin y - b‖ < ε := hypos hε_pos
    let U : Set (EuclideanSpace ℝ (Fin n)) := {z | ‖A.toEuclideanLin z - b‖ < ε}
    have hU_open : IsOpen U :=
      isOpen_lt
        ((LinearMap.continuous_of_finiteDimensional A.toEuclideanLin).sub continuous_const).norm
        continuous_const
    have hnhds : constraintSet A b ε ∈ nhds y :=
      Filter.mem_of_superset (hU_open.mem_nhds hy_lt) fun z hz ↦
        mem_constraintSet_iff.2 (le_of_lt hz)
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ _ (mem_of_mem_nhds hnhds), ?_⟩
    filter_upwards [hnhds] with w hw _
    exact hw

/-- First-order Fermat optimality characterization for Problem (P): under `(C1)`, `0 ≤ ε`, and
`(C5)`, `x` is a minimizer of Problem (P) if and only if
`0 ∈ objSubdiff f x + constrSubdiff A b ε x`. -/
theorem isProblemMinimizer_iff_zero_mem_opAdd_subdiff {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ}
    (hC1 : CondC1 f) (hε : 0 ≤ ε) (hC5 : CondC5 f A b ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsProblemMinimizer f A b ε x ↔
      x ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (objSubdiff f) (constrSubdiff A b ε)) := by
  by_cases hx : x ∈ constraintSet A b ε
  · have hri := exists_mem_intrinsicInterior_inter_of_condC5 hε hC5
    have hmin_iff :=
      VariationalAnalysis.isMinOn_iff_zero_mem_subdifferential_add_subdifferential_charIndicator
        hC1.2.1 hC1.2.2.1 (convex_constraintSet A b ε) hri hx
    rw [isProblemMinimizer_iff, and_iff_right hx, hmin_iff, MonotoneOperator.mem_zeroSet_iff,
      MonotoneOperator.mem_opAdd_iff]
    constructor
    · rintro ⟨u, hu, hneg⟩
      exact ⟨u, hu, -u, hneg, add_neg_cancel u⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv
      exact ⟨u, hu, hv_eq ▸ hv⟩
  · constructor
    · intro hmin
      exact absurd hmin.1 hx
    · rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
      rintro ⟨_, _, v, hv, _⟩
      exact absurd ((mem_constrSubdiff_iff.1 hv).1) hx

/-- Under Conditions `(C1)`, `0 ≤ ε`, `(C4)`, and `(C5)`, Problem (P) admits at least one
optimal solution. -/
theorem exists_isProblemMinimizer {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ}
    (hC1 : CondC1 f) (hε : 0 ≤ ε) (hC4 : CondC4 f A b ε) (hC5 : CondC5 f A b ε) :
    ∃ x : EuclideanSpace ℝ (Fin n), IsProblemMinimizer f A b ε x := by
  let C : Set (EuclideanSpace ℝ (Fin n)) := constraintSet A b ε
  obtain ⟨y, hy_dom, hy_C⟩ := exists_mem_intrinsicInterior_inter_of_condC5 hε hC5
  have hy_mem : y ∈ C := intrinsicInterior_subset hy_C
  have hy_top : f y ≠ ⊤ := intrinsicInterior_subset hy_dom
  have hf_gamma : VariationalAnalysis.InGamma0 f := ⟨hC1.2.2, hC1.1, hC1.2.1⟩
  have hC_gamma : VariationalAnalysis.InGamma0 (VariationalAnalysis.charIndicator C) :=
    VariationalAnalysis.inGamma0_charIndicator_iff.2
      ⟨⟨y, hy_mem⟩, isClosed_constraintSet A b ε, convex_constraintSet A b ε⟩
  have hg_gamma : VariationalAnalysis.InGamma0
      (fun z ↦ f z + VariationalAnalysis.charIndicator C z) :=
    hf_gamma.add_of_exists_ne_top hC_gamma ⟨y, hy_top, by simp [hy_mem]⟩
  have hg_coer : VariationalAnalysis.IsCoercive
      (fun z ↦ f z + VariationalAnalysis.charIndicator C z) := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]
    intro M
    rcases hC4 with hf_coer | hC_bdd
    · obtain ⟨R, hR⟩ := VariationalAnalysis.isCoercive_iff_forall_exists.1 hf_coer M
      refine ⟨R, fun z hz ↦ (hR z hz).trans ?_⟩
      simpa using add_le_add_right (VariationalAnalysis.charIndicator_nonneg C z) (f z)
    · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hC_bdd
      refine ⟨R + 1, fun z hz ↦ ?_⟩
      have hzC : z ∉ C := fun hzC ↦ by linarith [hR z hzC]
      rw [VariationalAnalysis.charIndicator_of_notMem hzC,
        EReal.add_top_of_ne_bot (hC1.2.2.1 z)]
      exact le_top
  obtain ⟨xStar, hxStar_min⟩ := hg_gamma.exists_isMinOn_of_isCoercive hg_coer
  rw [isMinOn_univ_iff] at hxStar_min
  have hxStar_mem : xStar ∈ C := by
    by_contra hxStar_not
    have hle := hxStar_min y
    rw [VariationalAnalysis.charIndicator_of_notMem hxStar_not,
      EReal.add_top_of_ne_bot (hC1.2.2.1 xStar),
      VariationalAnalysis.charIndicator_of_mem hy_mem, add_zero, top_le_iff] at hle
    exact hy_top hle
  refine ⟨xStar, hxStar_mem, isMinOn_iff.2 fun z hzC ↦ ?_⟩
  have hle := hxStar_min z
  rwa [VariationalAnalysis.charIndicator_of_mem hxStar_mem,
    VariationalAnalysis.charIndicator_of_mem hzC, add_zero, add_zero] at hle

/-- Under `(C1)`, `0 ≤ ε`, `(C4)`, `(C5)`, and `0 < α`, the Douglas–Rachford operator
`drOperator (objSubdiff f) (constrSubdiff A b ε) α 1` has at least one fixed point. -/
theorem nonempty_fixedPoints_drOperator {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε α : ℝ}
    (hC1 : CondC1 f) (hε : 0 ≤ ε) (hC4 : CondC4 f A b ε)
    (hC5 : CondC5 f A b ε) (hα : 0 < α) :
    (Function.fixedPoints
      (MonotoneOperator.drOperator (objSubdiff f) (constrSubdiff A b ε) α 1)).Nonempty := by
  have hA := isMaximalMonotone_objSubdiff hC1
  have hB := isMaximalMonotone_constrSubdiff (nonempty_constraintSet_of_condC3 hε hC5.condC3)
  obtain ⟨xStar, hxStar⟩ := exists_isProblemMinimizer hC1 hε hC4 hC5
  have hxStar_zer := (isProblemMinimizer_iff_zero_mem_opAdd_subdiff hC1 hε hC5 xStar).1 hxStar
  obtain ⟨wStar, hwStar, _⟩ :=
    (MonotoneOperator.mem_zeroSet_opAdd_iff_exists_fixedPoint_drOperator
      hA hB hα one_ne_zero).1 hxStar_zer
  exact ⟨wStar, hwStar⟩

end OptimalityAndExistence

/-! ### Section 2 & Appendix A: Main Convergence Theorem (Theorem 1) -/

section MainConvergence

private lemma lipschitzWith_one_projConstraint {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} (hne : (constraintSet A b ε).Nonempty) :
    LipschitzWith 1 (projConstraint A b ε) :=
  VariationalAnalysis.lipschitzWith_one_proximalOp
    (isProperPotential_charIndicator_constraintSet hne)
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (convex_constraintSet A b ε))
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 (isClosed_constraintSet A b ε))
    zero_lt_one

private lemma tendsto_of_tendsto_toWeakSpace_euclidean {n : ℕ}
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {zStar : EuclideanSpace ℝ (Fin n)}
    (hz : Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) (z k))
      atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) zStar))) :
    Tendsto z atTop (𝓝 zStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcoord : ∀ i : Fin n, Tendsto (fun k ↦ (z k - zStar) i) atTop (𝓝 0) := fun i ↦ by
    let eᵢ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ eᵢ
    have hℓ : ∀ v : EuclideanSpace ℝ (Fin n), ℓ v = v i := fun v ↦ by
      simp only [ℓ, eᵢ, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz) ℓ
    simp_rw [hℓ] at hev
    simpa using hev.sub_const (zStar i)
  have hsq : Tendsto (fun k ↦ ‖z k - zStar‖ ^ 2) atTop (𝓝 0) := by
    have hsum_fin : ∀ s : Finset (Fin n),
        Tendsto (fun k ↦ ∑ i ∈ s, ‖(z k - zStar) i‖ ^ 2) atTop (𝓝 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
          simpa [Finset.sum_insert hi] using ((hcoord i).norm.pow 2).add ih
    refine (hsum_fin Finset.univ).congr fun k ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Every primal iterate `x^k` generated by Algorithm 2 is feasible (`‖A x^k - b‖ ≤ ε`). -/
theorem ppIter_feasible {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ε α : ℝ}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖A.toEuclideanLin (ppIterX f A b ε α hα z₀ k) - b‖ ≤ ε := by
  rw [ppIterX_eq_projConstraint hε hC2 hC3 hα z₀ k, ← mem_constraintSet_iff]
  exact projConstraint_mem_constraintSet A b ε (nonempty_constraintSet_of_condC3 hε hC3) _

open MonotoneOperator in
/-- **Theorem 1**: under Conditions `(C1)`--`(C5)` and `0 < α`,
the sequences `{z^k}` and `{x^k}` generated by Algorithm 2 converge to limits `z^⋆` and `x^⋆`,
with `x^⋆` an optimal solution of Problem (P) and every iterate `x^k` feasible. -/
theorem tendsto_ppIterZ_and_ppIterX {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε α : ℝ}
    (hC1 : CondC1 f) (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε)
    (hC4 : CondC4 f A b ε) (hC5 : CondC5 f A b ε) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ zStar xStar : EuclideanSpace ℝ (Fin n),
      Tendsto (ppIterZ f A b ε α hα z₀) atTop (𝓝 zStar) ∧
      Tendsto (ppIterX f A b ε α hα z₀) atTop (𝓝 xStar) ∧
      IsProblemMinimizer f A b ε xStar ∧
      ∀ k : ℕ, ppIterX f A b ε α hα z₀ k ∈ constraintSet A b ε := by
  have hne : (constraintSet A b ε).Nonempty := nonempty_constraintSet_of_condC3 hε hC3
  have hA := isMaximalMonotone_objSubdiff hC1
  have hB := isMaximalMonotone_constrSubdiff hne
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    drOperator (objSubdiff f) (constrSubdiff A b ε) α 1
  have hT_firm : IsFirmlyNonexpansive T :=
    isFirmlyNonexpansive_iff_isAveraged_one_half.2
      (isAveraged_drOperator hA hB hα (by norm_num))
  have hfix := nonempty_fixedPoints_drOperator hC1 hε hC4 hC5 hα
  obtain ⟨zStar, ⟨hzStar_fix, hzStar_weak⟩, -⟩ :=
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
      (α := (1 : ℝ)) hT_firm.isStronglyQuasiNonexpansive_one hfix
      hT_firm.isWeaklyDemiclosedAtZero (γ := fun _ ↦ 1)
      (fun _ ↦ ⟨zero_le_one, by norm_num⟩)
      ⟨1, zero_lt_one, fun _ ↦ by norm_num⟩ z₀
  have hkm_eq : ∀ k : ℕ,
      krasnoselskiiMann T (fun _ ↦ 1) z₀ k = ppIterZ f A b ε α hα z₀ k := by
    intro k
    rw [ppIterZ_eq_iterate_drOperator hC1 hε hC2 hC3 hα z₀ k]
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [krasnoselskiiMann_succ, sub_self, zero_smul, zero_add, one_smul, ih,
          Function.iterate_succ_apply']
  simp_rw [hkm_eq] at hzStar_weak
  have hzStar_lim : Tendsto (ppIterZ f A b ε α hα z₀) atTop (𝓝 zStar) :=
    tendsto_of_tendsto_toWeakSpace_euclidean hzStar_weak
  let xStar : EuclideanSpace ℝ (Fin n) := projConstraint A b ε zStar
  have hxStar_lim : Tendsto (ppIterX f A b ε α hα z₀) atTop (𝓝 xStar) := by
    have hcomp : Tendsto (fun k ↦ projConstraint A b ε (ppIterZ f A b ε α hα z₀ k))
        atTop (𝓝 xStar) :=
      ((lipschitzWith_one_projConstraint hne).continuous.tendsto zStar).comp hzStar_lim
    refine hcomp.congr fun k ↦ ?_
    exact (ppIterX_eq_projConstraint hε hC2 hC3 hα z₀ k).symm
  have hxStar_zer : xStar ∈
      MonotoneOperator.zeroSet (MonotoneOperator.opAdd (objSubdiff f) (constrSubdiff A b ε)) := by
    have hres : xStar = MonotoneOperator.resolvent (constrSubdiff A b ε) α zStar :=
      (resolvent_constrSubdiff_eq_projConstraint hne hα zStar).symm
    rw [hres]
    exact MonotoneOperator.resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_drOperator
      hA hB hα one_ne_zero hzStar_fix
  have hxStar_min : IsProblemMinimizer f A b ε xStar :=
    (isProblemMinimizer_iff_zero_mem_opAdd_subdiff hC1 hε hC5 xStar).2 hxStar_zer
  exact ⟨zStar, xStar, hzStar_lim, hxStar_lim, hxStar_min,
    fun k ↦ mem_constraintSet_iff.2 (ppIter_feasible hε hC2 hC3 hα z₀ k)⟩

/-- Corollary of Theorem 1 for Algorithm 1 (`ε = 0`): under `(C1)`, `A.rank = m`, `(C3)`,
`(C4)`, `(C5)`, and `0 < α`, the sequences `ppZeroIterZ` and `ppZeroIterX` converge to limits
`z^⋆` and `x^⋆`, with `x^⋆` an optimal solution and every iterate `x^k` satisfying `A x^k = b`. -/
theorem tendsto_ppZeroIterZ_and_ppZeroIterX {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {α : ℝ}
    (hC1 : CondC1 f) (hrank : A.rank = m) (hC3 : CondC3 A b 0)
    (hC4 : CondC4 f A b 0) (hC5 : CondC5 f A b 0) (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ zStar xStar : EuclideanSpace ℝ (Fin n),
      Tendsto (ppZeroIterZ f A b α hα z₀) atTop (𝓝 zStar) ∧
      Tendsto (ppZeroIterX f A b α hα z₀) atTop (𝓝 xStar) ∧
      IsProblemMinimizer f A b 0 xStar ∧
      ∀ k : ℕ, A.toEuclideanLin (ppZeroIterX f A b α hα z₀ k) = b := by
  obtain ⟨zStar, xStar, hz, hx, hmin, hfeas⟩ :=
    tendsto_ppIterZ_and_ppIterX hC1 le_rfl (Or.inl hrank) hC3 hC4 hC5 hα z₀
  refine ⟨zStar, xStar, ?_, ?_, hmin, fun k ↦ ?_⟩
  · exact hz.congr fun k ↦ (ppZeroIterZ_eq_ppIterZ f A b α hα z₀ k).symm
  · exact hx.congr fun k ↦ (ppZeroIterX_eq_ppIterX f A b α hα z₀ k).symm
  · rw [ppZeroIterX_eq_ppIterX]
    have hnorm0 : ‖A.toEuclideanLin (ppIterX f A b 0 α hα z₀ k) - b‖ = 0 :=
      le_antisymm (mem_constraintSet_iff.1 (hfeas k)) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

end MainConvergence

/-! ### Non-Vacuity and Condition `(C4)` Sharpness Witnesses -/

section Witnesses

private lemma proxOp_halfNormSq_one {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    proxOp VariationalAnalysis.halfNormSq 1 zero_lt_one w = (1 / 2 : ℝ) • w := by
  symm
  rw [eq_proxOp_iff_isMin (f := VariationalAnalysis.halfNormSq)
    (Continuous.lowerSemicontinuous <|
      continuous_coe_real_ereal.comp (continuous_const.mul (continuous_norm.pow 2)))
    VariationalAnalysis.inGamma0_halfNormSq.convex_epigraph
    VariationalAnalysis.inGamma0_halfNormSq.isProperPotential zero_lt_one,
    isMinOn_univ_iff]
  intro z
  simp only [VariationalAnalysis.halfNormSq_apply, EReal.coe_one, one_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  set u : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • w
  have hu_norm : ‖u‖ ^ 2 = (1 / 4 : ℝ) * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; ring
  have huw_norm : ‖u - w‖ ^ 2 = (1 / 4 : ℝ) * ‖w‖ ^ 2 := by
    rw [show u - w = (-(1 / 2 : ℝ)) • w by dsimp only [u]; module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), mul_pow]; ring
  have hzu_norm : ‖z - u‖ ^ 2 = ‖z‖ ^ 2 - ⟪z, w⟫_ℝ + (1 / 4 : ℝ) * ‖w‖ ^ 2 := by
    dsimp only [u]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow]; ring
  have hzw_norm : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real z w
  linarith [sq_nonneg ‖z - u‖]

private lemma norm_toLp2_sq (x y : ℝ) :
    ‖WithLp.toLp 2 ![x, y]‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Concrete non-degenerate `Fin 2 × Fin 3` underdetermined linear system (`m = 2, n = 3`) with
`0 < ε` and infeasible initial point `z₀` (`ε < ‖A z₀ - b‖`), verifying joint satisfiability of
`(C1)`--`(C5)`, nontrivial projection at `k = 0`, feasibility of all iterates `x^k`, and
convergence `z^k → 0`, `x^k → 0` to the optimal solution `x^⋆ = 0`. -/
theorem exists_nontrivial_ppIter_convergence_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → EReal) (A : Matrix (Fin 2) (Fin 3) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (ε α : ℝ) (hα : 0 < α)
      (z₀ zStar xStar : EuclideanSpace ℝ (Fin 3)),
      A.rank = 2 ∧ 0 < ε ∧ ε < ‖A.toEuclideanLin z₀ - b‖ ∧
        CondC1 f ∧ CondC2 A ε ∧ CondC3 A b ε ∧ CondC4 f A b ε ∧ CondC5 f A b ε ∧
        ppIterX f A b ε α hα z₀ 0 = WithLp.toLp 2 ![2, 0, 2] ∧
        Tendsto (ppIterZ f A b ε α hα z₀) atTop (𝓝 zStar) ∧
        Tendsto (ppIterX f A b ε α hα z₀) atTop (𝓝 xStar) ∧
        IsProblemMinimizer f A b ε xStar ∧
        ∀ k : ℕ, ppIterX f A b ε α hα z₀ k ∈ constraintSet A b ε := by
  let f : EuclideanSpace ℝ (Fin 3) → EReal := VariationalAnalysis.halfNormSq
  let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let ε : ℝ := 1
  let α : ℝ := 1
  let z₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 0, 2]
  have hAx_sub : A.toEuclideanLin z₀ - b = WithLp.toLp 2 ![3, 0] := by
    ext i; fin_cases i <;> simp [A, z₀, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; norm_num
  have hnorm_Ax : ‖A.toEuclideanLin z₀ - b‖ = 3 := by
    have hsq : ‖A.toEuclideanLin z₀ - b‖ ^ 2 = 3 ^ 2 := by
      rw [hAx_sub, norm_toLp2_sq]; norm_num
    nlinarith [norm_nonneg (A.toEuclideanLin z₀ - b)]
  have hnorm_b : ‖b‖ = 1 := by
    have hsq : ‖b‖ ^ 2 = 1 ^ 2 := by
      rw [show b = WithLp.toLp 2 ![1, 0] from rfl, norm_toLp2_sq]; norm_num
    nlinarith [norm_nonneg b]
  have hrank : A.rank = 2 := by
    rw [← surjective_toEuclideanLin_iff_rank_eq]
    intro w
    exact ⟨WithLp.toLp 2 ![w 0, w 1, 0], by
      ext i; fin_cases i <;> simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]⟩
  have hC1 : CondC1 f :=
    ⟨Continuous.lowerSemicontinuous <|
        continuous_coe_real_ereal.comp (continuous_const.mul (continuous_norm.pow 2)),
      VariationalAnalysis.inGamma0_halfNormSq.convex_epigraph,
      VariationalAnalysis.inGamma0_halfNormSq.isProperPotential⟩
  have hy_eq : A.toEuclideanLin (WithLp.toLp 2 ![1, 0, 0]) - b = 0 := by
    ext i; fin_cases i <;> simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hC3 : CondC3 A b ε := ⟨WithLp.toLp 2 ![1, 0, 0], fun h ↦ absurd h one_ne_zero,
    fun _ ↦ by rw [hy_eq, norm_zero]; exact zero_lt_one⟩
  have hC5 : CondC5 f A b ε := by
    have hdom : {z : EuclideanSpace ℝ (Fin 3) | f z ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _
    refine ⟨WithLp.toLp 2 ![1, 0, 0], ?_, fun h ↦ absurd h one_ne_zero,
      fun _ ↦ by rw [hy_eq, norm_zero]; exact zero_lt_one⟩
    rw [hdom, TauCeti.intrinsicInterior_univ]; exact Set.mem_univ _
  have hx0 : ppIterX f A b ε α zero_lt_one z₀ 0 = WithLp.toLp 2 ![2, 0, 2] := by
    rw [ppIterX_eq_projConstraint zero_le_one (Or.inr zero_lt_one) hC3 zero_lt_one z₀ 0,
      ppIterZ_zero]
    set u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 2]
    have huC : u ∈ constraintSet A b ε := by
      have hAu_sub : A.toEuclideanLin u - b = WithLp.toLp 2 ![1, 0] := by
        ext i; fin_cases i <;> simp [A, u, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; norm_num
      have hsq : ‖A.toEuclideanLin u - b‖ ^ 2 = 1 ^ 2 := by
        rw [hAu_sub, norm_toLp2_sq]; norm_num
      exact mem_constraintSet_iff.2 (by nlinarith [norm_nonneg (A.toEuclideanLin u - b)])
    symm
    rw [eq_projConstraint_iff_inner_nonpos A b ε ⟨u, huC⟩ z₀ u]
    refine ⟨huC, fun z hzC ↦ ?_⟩
    have hAz_sq : ‖A.toEuclideanLin z - b‖ ^ 2 ≤ 1 := by
      simpa [ε] using pow_le_pow_left₀ (norm_nonneg _) (mem_constraintSet_iff.1 hzC) 2
    have hz0_sq : (z 0 - 1) ^ 2 + z 1 ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hAz_sq
      have h0 : (A.toEuclideanLin z - b) 0 = z 0 - 1 := by
        simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; rfl
      have h1 : (A.toEuclideanLin z - b) 1 = z 1 := by
        simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; rfl
      simpa [h0, h1, Real.norm_eq_abs, sq_abs] using hAz_sq
    have hz0_le : z 0 ≤ 2 := by nlinarith [sq_nonneg (z 1)]
    have hinner : ⟪z - u, z₀ - u⟫_ℝ = 2 * (z 0 - 2) := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, PiLp.sub_apply, z₀, u,
        RCLike.inner_apply, conj_trivial]; norm_num
    linarith
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 1]
  have hstep_zk : ∀ k : ℕ, ppStepX A b ε ((2 : ℝ)⁻¹ ^ k • w) = (2 : ℝ)⁻¹ ^ k • w := by
    intro k
    set zk : EuclideanSpace ℝ (Fin 3) := (2 : ℝ)⁻¹ ^ k • w
    have hpow_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ k := pow_nonneg (by norm_num) k
    have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hzk_feas : ‖A.toEuclideanLin zk - b‖ ≤ ε := by
      have hsub : A.toEuclideanLin zk - b = WithLp.toLp 2 ![(2 : ℝ)⁻¹ ^ k * 2 - 1, 0] := by
        ext i; fin_cases i <;>
          simp [A, zk, w, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      have hsq : ‖A.toEuclideanLin zk - b‖ ^ 2 ≤ 1 ^ 2 := by
        rw [hsub, norm_toLp2_sq]; nlinarith
      nlinarith [norm_nonneg (A.toEuclideanLin zk - b)]
    rw [ppStepX_def, ite_eq_left hzk_feas]
  have hz_succ : ∀ k : ℕ, ppIterZ f A b ε α zero_lt_one z₀ (k + 1) = (2 : ℝ)⁻¹ ^ k • w := by
    intro k
    induction k with
    | zero =>
        rw [ppIterZ_succ, ppStepZ_def, ppIterZ_zero]
        have hx0' : ppStepX A b ε z₀ = WithLp.toLp 2 ![2, 0, 2] := hx0
        rw [hx0', proxOp_halfNormSq_one, pow_zero, one_smul]
        ext i; fin_cases i <;> simp [z₀, w] <;> norm_num
    | succ k ih =>
        rw [ppIterZ_succ, ppStepZ_def, ih, hstep_zk k, two_smul, add_sub_cancel_right,
          add_sub_cancel_left, proxOp_halfNormSq_one, smul_smul, pow_succ']
        congr 1; norm_num
  have hz_lim :
      Tendsto (ppIterZ f A b ε α zero_lt_one z₀) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 3))) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [hz_succ]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).smul_const w
  have hx_succ : ∀ k : ℕ, ppIterX f A b ε α zero_lt_one z₀ (k + 1) = (2 : ℝ)⁻¹ ^ k • w :=
    fun k ↦ by rw [ppIterX_def, hz_succ k, hstep_zk k]
  have hx_lim :
      Tendsto (ppIterX f A b ε α zero_lt_one z₀) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 3))) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [hx_succ]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).smul_const w
  have hmin0 : IsProblemMinimizer f A b ε 0 := by
    refine ⟨mem_constraintSet_iff.2 ?_, isMinOn_iff.2 fun z _ ↦ ?_⟩
    · simp only [map_zero, zero_sub, norm_neg, ε]
      exact hnorm_b.le
    · simp only [f, VariationalAnalysis.halfNormSq_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, EReal.coe_zero, EReal.coe_nonneg]
      positivity
  exact ⟨f, A, b, ε, α, zero_lt_one, z₀, 0, 0, hrank, zero_lt_one,
    by rw [hnorm_Ax]; norm_num, hC1, Or.inr zero_lt_one, hC3,
    Or.inl VariationalAnalysis.isCoercive_halfNormSq, hC5, hx0, hz_lim, hx_lim, hmin0,
    fun k ↦ mem_constraintSet_iff.2
      (ppIter_feasible zero_le_one (Or.inr zero_lt_one) hC3 zero_lt_one z₀ k)⟩

/-- Sharpness counterexample for Condition `(C4)`: when `(C1)`, `(C2)`, `(C3)`, and `(C5)` hold
(with `0 < ε` and `0 < α`) but `(C4)` fails, both `{z^k}` and `{x^k}` generated by Algorithm 2
can diverge. -/
theorem exists_counterexample_not_condC4_divergent :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EReal) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 1)) (ε α : ℝ) (hα : 0 < α)
      (z₀ : EuclideanSpace ℝ (Fin 2)),
      0 < ε ∧ CondC1 f ∧ CondC2 A ε ∧ CondC3 A b ε ∧ ¬ CondC4 f A b ε ∧ CondC5 f A b ε ∧
        (¬ ∃ zStar : EuclideanSpace ℝ (Fin 2),
          Tendsto (ppIterZ f A b ε α hα z₀) atTop (𝓝 zStar)) ∧
        (¬ ∃ xStar : EuclideanSpace ℝ (Fin 2),
          Tendsto (ppIterX f A b ε α hα z₀) atTop (𝓝 xStar)) := by
  let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((-x 1 : ℝ) : EReal)
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let ε : ℝ := 1
  let α : ℝ := 1
  let z₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hC1 : CondC1 f := by
    refine ⟨(continuous_coe_real_ereal.comp
        (continuous_neg.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).lowerSemicontinuous,
      fun ⟨u, ru⟩ hu ⟨v, rv⟩ hv a b₀ ha hb₀ hab ↦ ?_,
      ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩⟩
    simp only [Set.mem_ofPred_eq, f, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at hu hv ⊢
    nlinarith
  have hC3 : CondC3 A b ε :=
    ⟨0, fun h ↦ absurd h one_ne_zero, fun _ ↦ by simp [b, ε]⟩
  have hC5 : CondC5 f A b ε := by
    have hdom : {z : EuclideanSpace ℝ (Fin 2) | f z ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _
    refine ⟨0, ?_, fun h ↦ absurd h one_ne_zero, fun _ ↦ by simp [b, ε]⟩
    rw [hdom, TauCeti.intrinsicInterior_univ]; exact Set.mem_univ _
  have hray_mem : ∀ k : ℕ, WithLp.toLp 2 ![0, (k : ℝ)] ∈ constraintSet A b ε := fun k ↦ by
    have hsub : A.toEuclideanLin (WithLp.toLp 2 ![0, (k : ℝ)]) - b = 0 := by
      ext i; fin_cases i
      simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [mem_constraintSet_iff, hsub, norm_zero]
    exact zero_le_one
  have hray_norm : ∀ k : ℕ, ‖WithLp.toLp 2 ![0, (k : ℝ)]‖ = (k : ℝ) := fun k ↦ by
    have hsq : ‖WithLp.toLp 2 ![0, (k : ℝ)]‖ ^ 2 = (k : ℝ) ^ 2 := by
      rw [norm_toLp2_sq]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, (k : ℝ)]), Nat.cast_nonneg (α := ℝ) k]
  have hnotC4 : ¬ CondC4 f A b ε := by
    rintro (hcoer | hbdd)
    · obtain ⟨R, hR⟩ := VariationalAnalysis.isCoercive_iff_forall_exists.1 hcoer 1
      obtain ⟨k, hk⟩ := exists_nat_ge (max R 0)
      have hle : R ≤ ‖WithLp.toLp 2 ![0, (k : ℝ)]‖ :=
        (le_max_left R 0).trans (hk.trans_eq (hray_norm k).symm)
      have h1 := hR (WithLp.toLp 2 ![0, (k : ℝ)]) hle
      simp only [f, EReal.coe_le_coe_iff, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbdd
      obtain ⟨k, hk⟩ := exists_nat_gt (max R 0)
      have hle : ‖WithLp.toLp 2 ![0, (k : ℝ)]‖ ≤ R := hR _ (hray_mem k)
      rw [hray_norm k] at hle
      linarith [le_max_left R 0]
  have hprox : ∀ w : EuclideanSpace ℝ (Fin 2),
      proxOp f 1 zero_lt_one w = w + WithLp.toLp 2 ![0, 1] := fun w ↦ by
    symm
    rw [eq_proxOp_iff_isMin hC1.1 hC1.2.1 hC1.2.2 zero_lt_one, isMinOn_univ_iff]
    intro z
    simp only [f, EReal.coe_one, one_mul, ← EReal.coe_add, EReal.coe_le_coe_iff,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.add_apply, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (z 0 - w 0), sq_nonneg (z 1 - w 1 - 1)]
  have hz_eq : ∀ k : ℕ,
      ppIterZ f A b ε α zero_lt_one z₀ k = WithLp.toLp 2 ![0, (k : ℝ)] := fun k ↦ by
    induction k with
    | zero =>
        ext i; fin_cases i <;> simp [z₀]
    | succ k ih =>
        rw [ppIterZ_succ, ppStepZ_def, ih]
        set zk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (k : ℝ)]
        have hfeas : ‖A.toEuclideanLin zk - b‖ ≤ ε := mem_constraintSet_iff.1 (hray_mem k)
        have hx : ppStepX A b ε zk = zk := by rw [ppStepX_def, ite_eq_left hfeas]
        rw [hx, two_smul, add_sub_cancel_right, hprox, add_sub_cancel_left]
        ext i; fin_cases i <;> simp [zk]
  have hx_eq : ∀ k : ℕ,
      ppIterX f A b ε α zero_lt_one z₀ k = WithLp.toLp 2 ![0, (k : ℝ)] := fun k ↦ by
    rw [ppIterX_def, hz_eq k, ppStepX_def, ite_eq_left (mem_constraintSet_iff.1 (hray_mem k))]
  have hnot_lim : ∀ u : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ k, u k = WithLp.toLp 2 ![0, (k : ℝ)]) →
      ¬ ∃ uStar : EuclideanSpace ℝ (Fin 2), Tendsto u atTop (𝓝 uStar) := by
    rintro u hu ⟨uStar, huStar⟩
    have hnorm : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop (𝓝 ‖uStar‖) :=
      (continuous_norm.continuousAt.tendsto.comp huStar).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [hu k, hray_norm k]
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hnorm).2 (‖uStar‖ + 1) (lt_add_one _))
    obtain ⟨k, hk⟩ := exists_nat_gt (max (N : ℝ) (‖uStar‖ + 1))
    have hkN : N ≤ k :=
      Nat.le_of_lt (by exact_mod_cast (le_max_left (N : ℝ) (‖uStar‖ + 1)).trans_lt hk)
    linarith [hN k hkN, (le_max_right (N : ℝ) (‖uStar‖ + 1)).trans_lt hk]
  exact ⟨f, A, b, ε, α, zero_lt_one, z₀, zero_lt_one, hC1, Or.inr zero_lt_one, hC3,
    hnotC4, hC5, hnot_lim _ hz_eq, hnot_lim _ hx_eq⟩

end Witnesses

end Papers.arxiv_2407_16998
