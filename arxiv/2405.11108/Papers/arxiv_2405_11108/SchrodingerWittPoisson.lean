module

public import Papers.arxiv_2405_11108.SchrodingerWittHalfDeriv

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Transposed Poisson Structures on $\mathcal{W}(a, -1, s)$

Classifies all transposed Poisson algebra structures on the deformative Schrödinger-Witt Lie
algebras `SchrodingerWitt a (-1) s` (`main.tex:790-793`):

1. **Isomorphism compatibility**: `equivHalf` intertwines the commutative associative product
   `SchrodingerWitt.commMul` and every mutation `SchrodingerWitt.mutationMul w`, yielding a
   `LieAlgebra.TransposedPoissonEquiv`.
2. **Classification (`main.tex:790-793`)**:
   - `exists_mutation_of_isTransposedPoissonAlgebra_half` (and
     `exists_mutation_of_isTransposedPoissonAlgebra` for arbitrary `s ∈ {0, 1/2}`): every
     transposed Poisson algebra multiplication `mul` on `SchrodingerWitt a (-1) s` is not a Poisson
     multiplication and equals `mutationMul w` for a nonzero `w`.
   - `isTransposedPoissonAlgebra_mutationMul`: conversely, every nonzero `w` produces a
     transposed Poisson algebra structure `mutationMul w` that is not a Poisson algebra.

## Main declarations

- `Papers.arxiv_2405_11108.equivHalf_commMul`,
  `Papers.arxiv_2405_11108.equivHalf_mutationMul`,
  `Papers.arxiv_2405_11108.transposedPoissonEquiv_equivHalf`.
- `Papers.arxiv_2405_11108.not_isPoissonMul_mutationMul`.
- `Papers.arxiv_2405_11108.exists_mutation_of_isTransposedPoissonAlgebra`,
  `Papers.arxiv_2405_11108.exists_mutation_of_isTransposedPoissonAlgebra_half`,
  `Papers.arxiv_2405_11108.isTransposedPoissonAlgebra_mutationMul`,
  `Papers.arxiv_2405_11108.isTransposedPoissonAlgebra_iff_exists_mutation`.

## Source correspondence

From `main.tex`:
- Theorem (`main.tex:790-793`; proof `794-812, 815-824, 829-834, 838-861, 863-868`):
  `exists_mutation_of_isTransposedPoissonAlgebra_half`,
  `exists_mutation_of_isTransposedPoissonAlgebra`,
  `isTransposedPoissonAlgebra_mutationMul`,
  `isTransposedPoissonAlgebra_iff_exists_mutation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_11108

section EquivAndNonPoisson

/-- `SchrodingerWitt.equivHalf a b` preserves the commutative associative product
`SchrodingerWitt.commMul`. -/
theorem equivHalf_commMul (a b : ℂ) (x y : SchrodingerWitt (a + 1) b sZero) :
    SchrodingerWitt.equivHalf a b (SchrodingerWitt.commMul x y) =
      SchrodingerWitt.commMul (SchrodingerWitt.equivHalf a b x)
        (SchrodingerWitt.equivHalf a b y) := by
  apply SchrodingerWitt.ext
  · rfl
  · simp only [SchrodingerWitt.equivHalf_apply, SchrodingerWitt.commMul_apply,
      SchrodingerWitt.shiftMon_sZero, SchrodingerWitt.shiftMon_sHalf, mul_one]
    ring
  · rfl

/-- `SchrodingerWitt.equivHalf a b` preserves every mutation product
`SchrodingerWitt.mutationMul w`. -/
theorem equivHalf_mutationMul (a b : ℂ) (w x y : SchrodingerWitt (a + 1) b sZero) :
    SchrodingerWitt.equivHalf a b (SchrodingerWitt.mutationMul w x y) =
      SchrodingerWitt.mutationMul (SchrodingerWitt.equivHalf a b w)
        (SchrodingerWitt.equivHalf a b x) (SchrodingerWitt.equivHalf a b y) := by
  simp only [SchrodingerWitt.mutationMul_apply, equivHalf_commMul]

/-- `SchrodingerWitt.equivHalf a b` induces a `LieAlgebra.TransposedPoissonEquiv` between
mutations of `W`. -/
noncomputable def transposedPoissonEquiv_equivHalf (a b : ℂ)
    (w : SchrodingerWitt (a + 1) b sZero) :
    LieAlgebra.TransposedPoissonEquiv (SchrodingerWitt.mutationMul w)
      (SchrodingerWitt.mutationMul (SchrodingerWitt.equivHalf a b w)) where
  toLieEquiv := SchrodingerWitt.equivHalf a b
  map_mul' x y := equivHalf_mutationMul a b w x y

private lemma commMul_L_zero_left {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (w : SchrodingerWitt a b s) :
    SchrodingerWitt.commMul (SchrodingerWitt.L a b s 0) w = w := by
  apply SchrodingerWitt.ext <;>
  · simp only [SchrodingerWitt.commMul_apply, SchrodingerWitt.L_lVal, SchrodingerWitt.L_iVal,
      SchrodingerWitt.L_yVal, ← AddMonoidAlgebra.one_def, one_mul, mul_zero, zero_mul, add_zero]

/-- Every nonzero mutation `SchrodingerWitt.mutationMul w` on `SchrodingerWitt a (-1) s` fails
to be a Poisson multiplication. -/
theorem not_isPoissonMul_mutationMul {a : ℂ}
    (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹})
    {w : SchrodingerWitt a (-1) s} (hw : w ≠ 0) :
    ¬ IsPoissonMul (SchrodingerWitt.mutationMul w) := by
  refine not_isPoissonMul_of_isTransposedPoissonMul two_ne_zero
    (SchrodingerWitt.isTransposedPoissonMul_mutationMul w)
    ⟨SchrodingerWitt.L a (-1) s 1, SchrodingerWitt.L a (-1) s 0,
      SchrodingerWitt.L a (-1) s (-1), ?_⟩
  rw [SchrodingerWitt.lie_L_L, Int.cast_zero, Int.cast_one, zero_sub, add_zero, map_smul,
    SchrodingerWitt.mutationMul_apply, SchrodingerWitt.commMul_comm _ w,
    SchrodingerWitt.commMul_assoc, SchrodingerWitt.commMul_L_L, neg_add_cancel,
    SchrodingerWitt.commMul_comm w, commMul_L_zero_left]
  intro h0
  have hneg : (-1 : ℂ) ≠ 0 := by norm_num
  exact hw ((smul_eq_zero.mp h0).resolve_left hneg)

end EquivAndNonPoisson

section Classification

/-- Classification of transposed Poisson algebra structures on `SchrodingerWitt a (-1) s`
for arbitrary `s ∈ {0, 1/2}` (`main.tex:790-793`): any transposed Poisson algebra structure
on `SchrodingerWitt a (-1) s` is not a Poisson algebra and is a nonzero mutation
`SchrodingerWitt.mutationMul w` of `W`. -/
theorem exists_mutation_of_isTransposedPoissonAlgebra {a : ℂ}
    (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹})
    {mul : SchrodingerWitt a (-1) s →ₗ[ℂ]
      SchrodingerWitt a (-1) s →ₗ[ℂ] SchrodingerWitt a (-1) s}
    (hmul : LieAlgebra.IsTransposedPoissonAlgebra mul) :
    ¬ IsPoissonMul mul ∧
      ∃ w : SchrodingerWitt a (-1) s, w ≠ 0 ∧ mul = SchrodingerWitt.mutationMul w := by
  let w : SchrodingerWitt a (-1) s :=
    mul (SchrodingerWitt.L a (-1) s 0) (SchrodingerWitt.L a (-1) s 0)
  have hleft : ∀ x : SchrodingerWitt a (-1) s,
      mul x = SchrodingerWitt.commMul (mul x (SchrodingerWitt.L a (-1) s 0)) := fun x ↦ by
    have hder : IsHalfDerivation (mul x) :=
      hmul.isTransposedPoissonMul.isDeltaDerivation_mulLeft (mul_inv_cancel₀ two_ne_zero) x
    exact exists_commMul_of_isHalfDerivation hder
  have hmul_eq : mul = SchrodingerWitt.mutationMul w := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [SchrodingerWitt.mutationMul_apply]
    calc
      mul x y = SchrodingerWitt.commMul (mul x (SchrodingerWitt.L a (-1) s 0)) y :=
        LinearMap.congr_fun (hleft x) y
      _ = SchrodingerWitt.commMul (mul (SchrodingerWitt.L a (-1) s 0) x) y := by
        rw [hmul.isTransposedPoissonMul.mul_comm]
      _ = SchrodingerWitt.commMul (SchrodingerWitt.commMul w x) y := by
        rw [LinearMap.congr_fun (hleft (SchrodingerWitt.L a (-1) s 0)) x]
      _ = SchrodingerWitt.commMul (SchrodingerWitt.commMul x w) y := by
        rw [SchrodingerWitt.commMul_comm w x]
  have hw : w ≠ 0 := by
    intro hw0
    apply hmul.mul_ne_zero
    rw [hmul_eq, hw0]
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    change SchrodingerWitt.mutationMul (0 : SchrodingerWitt a (-1) s) x y = 0
    rw [SchrodingerWitt.mutationMul_apply, map_zero, map_zero, LinearMap.zero_apply]
  exact ⟨hmul_eq ▸ not_isPoissonMul_mutationMul s hw, w, hw, hmul_eq⟩

/-- **Classification theorem** (`main.tex:790-793`): every transposed Poisson algebra structure
on `SchrodingerWitt a (-1) sHalf` is not a Poisson algebra and is a nonzero mutation
`SchrodingerWitt.mutationMul w` of the commutative associative algebra `W`. -/
theorem exists_mutation_of_isTransposedPoissonAlgebra_half {a : ℂ}
    {mul : SchrodingerWitt a (-1) sHalf →ₗ[ℂ]
      SchrodingerWitt a (-1) sHalf →ₗ[ℂ] SchrodingerWitt a (-1) sHalf}
    (hmul : LieAlgebra.IsTransposedPoissonAlgebra mul) :
    ¬ IsPoissonMul mul ∧
      ∃ w : SchrodingerWitt a (-1) sHalf, w ≠ 0 ∧ mul = SchrodingerWitt.mutationMul w :=
  exists_mutation_of_isTransposedPoissonAlgebra sHalf hmul

/-- Converse of the classification theorem (`main.tex:791-793`, `main.tex:865-866`): for any
nonzero `w : SchrodingerWitt a (-1) s`, the mutation `SchrodingerWitt.mutationMul w` defines a
transposed Poisson algebra structure on `SchrodingerWitt a (-1) s` that is not a Poisson
algebra. -/
theorem isTransposedPoissonAlgebra_mutationMul {a : ℂ}
    (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹})
    {w : SchrodingerWitt a (-1) s} (hw : w ≠ 0) :
    LieAlgebra.IsTransposedPoissonAlgebra (SchrodingerWitt.mutationMul w) ∧
      ¬ IsPoissonMul (SchrodingerWitt.mutationMul w) := by
  have hmul0 : SchrodingerWitt.mutationMul w ≠ 0 := by
    intro h0
    have hval := LinearMap.congr_fun
      (LinearMap.congr_fun h0 (SchrodingerWitt.L a (-1) s 0))
      (SchrodingerWitt.L a (-1) s 0)
    rw [SchrodingerWitt.mutationMul_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      commMul_L_zero_left, SchrodingerWitt.commMul_comm w, commMul_L_zero_left] at hval
    exact hw hval
  have hbr : ∃ x y : SchrodingerWitt a (-1) s, ⁅x, y⁆ ≠ 0 := by
    refine ⟨SchrodingerWitt.L a (-1) s 0, SchrodingerWitt.L a (-1) s 1, fun h0 ↦ ?_⟩
    have h1 : (⁅SchrodingerWitt.L a (-1) s 0, SchrodingerWitt.L a (-1) s 1⁆).lVal.coeff 1 =
        1 := by simp
    rw [h0, SchrodingerWitt.zero_lVal, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h1
    exact zero_ne_one h1
  exact ⟨⟨hmul0, hbr, SchrodingerWitt.isTransposedPoissonMul_mutationMul w⟩,
    not_isPoissonMul_mutationMul s hw⟩

/-- Complete characterization of transposed Poisson algebra structures on
`SchrodingerWitt a (-1) s`: `mul` defines a transposed Poisson algebra structure (necessarily
non-Poisson) if and only if `mul = SchrodingerWitt.mutationMul w` for some nonzero `w`. -/
theorem isTransposedPoissonAlgebra_iff_exists_mutation {a : ℂ}
    (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹})
    (mul : SchrodingerWitt a (-1) s →ₗ[ℂ]
      SchrodingerWitt a (-1) s →ₗ[ℂ] SchrodingerWitt a (-1) s) :
    LieAlgebra.IsTransposedPoissonAlgebra mul ↔
      ∃ w : SchrodingerWitt a (-1) s, w ≠ 0 ∧ mul = SchrodingerWitt.mutationMul w :=
  ⟨fun h ↦ (exists_mutation_of_isTransposedPoissonAlgebra s h).2,
    fun ⟨_, hw, hmul⟩ ↦ hmul ▸ (isTransposedPoissonAlgebra_mutationMul s hw).1⟩

end Classification

end Papers.arxiv_2405_11108
