module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Bobadilla Osses, Mauricio Godoy
   Molina, "Left-invariant distributions and metric Hamiltonians on ${\rm SL}(n,{\mathbb R})$
   induced by its Killing form", arXiv:2410.15478, https://arxiv.org/abs/2410.15478. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.DynkinIndex
public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

import PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.Prod
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Preliminaries on $\mathrm{SL}(n, \mathbb{R})$ and Sub-Pseudo-Riemannian Metrics

Formalization of Section 2 of Bobadilla Osses and Godoy Molina,
*Left-invariant distributions and metric Hamiltonians on $\mathrm{SL}(n, \mathbb{R})$ induced by
its Killing form* (`arXiv:2410.15478v1`), under standard Lean axioms:

1. **Simplicity and Killing form of $\mathfrak{sl}(n, \mathbb{R})$**:
   simplicity (`sl_isSimple`) for $n \ge 2$, nondegeneracy of the trace form
   (`traceBilinForm_fin_nondegenerate`) and of the Killing form (`sl_isKilling`), the formula
   $\kappa(X, Y) = 2n\,\mathrm{tr}(XY)$ (`killingForm_eq_two_mul_dim_mul_traceBilinForm`), and
   $\mathrm{Ad}$-invariance under $\mathrm{SL}(n, \mathbb{R})$ conjugation
   (`ad_conj_traceBilinForm`).
2. **Lie algebra of $\mathrm{SL}(n, \mathbb{R})$ and left-invariant vector fields**: the
canonical Lie-algebra isomorphism `groupLieAlgebraEquivSl` from the
   tangent space at the identity to $\mathfrak{sl}(n, \mathbb{R})$, matrix representation of
   left-invariant vector fields `coe_mfderiv_subtypeVal_mulInvariantVectorField` ($V(x) = xv$),
   and identification of the group adjoint action with matrix conjugation
   `groupLieAlgebraEquivSl_adjointContinuousLinearMap`.
3. **Bi-invariant ambient metric, momentum functions, and metric index**:
   the trace-induced bilinear form `slIdentityBilinForm`, the bi-invariant smooth nondegenerate
   ambient metric `slAmbientMetric` (`slAmbientMetric_biInvariant`), momentum functions
   `momentumFun` with linearity and smoothness (`contMDiff_momentumFun`), and the negative index
   of inertia of a bilinear form on a subspace (`subspaceIndex`,
   `subspaceIndex_eq_finrank_of_isCompl`).

## Main declarations

* `Papers.arxiv_2410_15478.sl_isSimple`
* `Papers.arxiv_2410_15478.traceBilinForm_fin_nondegenerate`
* `Papers.arxiv_2410_15478.killingForm_eq_two_mul_dim_mul_traceBilinForm`
* `Papers.arxiv_2410_15478.sl_isKilling`
* `Papers.arxiv_2410_15478.conjLieEquiv`, `Papers.arxiv_2410_15478.ad_conj_traceBilinForm`
* `Papers.arxiv_2410_15478.groupLieAlgebraEquivSl`
* `Papers.arxiv_2410_15478.coe_mfderiv_subtypeVal_mulInvariantVectorField`
* `Papers.arxiv_2410_15478.groupLieAlgebraEquivSl_adjointContinuousLinearMap`
* `Papers.arxiv_2410_15478.slIdentityBilinForm`, `Papers.arxiv_2410_15478.slAmbientMetric`
* `Papers.arxiv_2410_15478.slAmbientMetric_biInvariant`
* `Papers.arxiv_2410_15478.momentumFun`, `Papers.arxiv_2410_15478.contMDiff_momentumFun`
* `Papers.arxiv_2410_15478.subspaceIndex`,
  `Papers.arxiv_2410_15478.subspaceIndex_eq_finrank_of_isCompl`

## Source correspondence

* `main.tex` (`arXiv:2410.15478v1`):
  * Section `\label{sec:prelim}`, Subsection `\label{ssec:sl}` (lines 81–98):
    `sl_isSimple`, `killingForm_eq_two_mul_dim_mul_traceBilinForm`, `sl_isKilling`,
    `ad_conj_traceBilinForm`, `groupLieAlgebraEquivSl`,
    `coe_mfderiv_subtypeVal_mulInvariantVectorField`,
    `groupLieAlgebraEquivSl_adjointContinuousLinearMap`.
  * Subsection `\label{ssec:bg}` (lines 99–141):
    `slIdentityBilinForm`, `slAmbientMetric`, `slAmbientMetric_biInvariant`, `momentumFun`,
    `contMDiff_momentumFun`, `subspaceIndex`, `subspaceIndex_eq_finrank_of_isCompl`.

## Formalization Notes

Line 84 of `main.tex` (`arXiv:2410.15478v1`) remarks in passing that for real Lie algebras,
simplicity is equivalent to nondegeneracy of the Killing form; nondegeneracy of the Killing form
instead characterizes semisimplicity (`killingForm_sl2_prod_nondegenerate_and_not_isSimple`), while
`sl_isSimple` and `sl_isKilling` establish both properties directly for
$\mathfrak{sl}(n, \mathbb{R})$ ($n \ge 2$).
-/

public section

namespace Papers.arxiv_2410_15478

open scoped ContDiff Manifold Matrix.Norms.Operator

/-! ## 1. Simplicity and Killing form of `sl (Fin n) ℝ` -/

section SlKilling

open LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma card_fin_real_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    ((Fintype.card (Fin n) : ℕ) : ℝ) ≠ 0 := by
  rw [Fintype.card_fin]
  exact Nat.cast_ne_zero.mpr (by omega)

/-- For `n ≥ 2`, the real special linear Lie algebra `sl (Fin n) ℝ` is simple: it is non-abelian
and admits no nonzero proper Lie ideals. -/
theorem sl_isSimple (n : ℕ) (hn : 2 ≤ n) : LieAlgebra.IsSimple ℝ (sl (Fin n) ℝ) where
  non_abelian := sl_non_abelian (Fin n) ℝ (by rw [Fintype.card_fin]; omega)
  eq_bot_or_eq_top I := by
    rcases eq_or_ne I ⊥ with rfl | hI
    · exact Or.inl rfl
    refine Or.inr (eq_top_iff.mpr fun Z _ ↦ ?_)
    have hcard : Nonempty (Fin n) → IsUnit (Fintype.card (Fin n) : ℝ) := fun _ ↦
      isUnit_iff_ne_zero.mpr (card_fin_real_ne_zero (by omega))
    let I' : LieIdeal ℝ (Matrix (Fin n) (Fin n) ℝ) :=
      { __ := I.toSubmodule.map (sl (Fin n) ℝ).incl.toLinearMap
        lie_mem := by
          rintro A _ ⟨X, hX, rfl⟩
          obtain ⟨Y, r, rfl⟩ := TauCeti.exists_sl_add_smul_one_eq hcard A
          refine ⟨⁅Y, X⁆, I.lie_mem hX, ?_⟩
          have hr : ⁅r • (1 : Matrix (Fin n) (Fin n) ℝ), (X : Matrix (Fin n) (Fin n) ℝ)⁆ = 0 := by
            rw [smul_lie, LieRing.of_associative_ring_bracket, Matrix.one_mul, Matrix.mul_one,
              sub_self, smul_zero]
          rw [LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, LieSubalgebra.coe_bracket,
            add_lie, hr, add_zero] }
    have hIsub : I.toSubmodule ≠ ⊥ := fun hbot ↦
      hI (LieSubmodule.toSubmodule_injective hbot)
    obtain ⟨X, hXI, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIsub
    have hXI' : (X : Matrix (Fin n) (Fin n) ℝ) ∈ I' := ⟨X, hXI, rfl⟩
    have hXc : (X : Matrix (Fin n) (Fin n) ℝ) ∉
        LieAlgebra.center ℝ (Matrix (Fin n) (Fin n) ℝ) := by
      intro hc
      obtain ⟨r, hr⟩ := TauCeti.mem_center_matrix_iff.mp hc
      have htr : ((r • (1 : Matrix (Fin n) (Fin n) ℝ)).trace) = 0 := by
        rw [← hr]; exact mem_sl_iff.mp X.2
      simp only [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin] at htr
      have hr0 : r = 0 := (mul_eq_zero.mp htr).resolve_right (Nat.cast_ne_zero.mpr (by omega))
      apply hX0
      apply Subtype.ext
      simpa [hr0] using hr
    have hle := TauCeti.slIdeal_le_of_notMem_center I' two_ne_zero hXI' hXc
    have hZ : (Z : Matrix (Fin n) (Fin n) ℝ) ∈ I' :=
      hle (TauCeti.mem_slIdeal_iff.mpr (mem_sl_iff.mp Z.2))
    obtain ⟨W, hWI, hWZ⟩ := hZ
    exact Subtype.ext hWZ ▸ hWI

/-- The normalized trace bilinear form `traceBilinForm (Fin n) ℝ` on `sl (Fin n) ℝ` is
nondegenerate for every `n : ℕ`. -/
theorem traceBilinForm_fin_nondegenerate (n : ℕ) :
    (traceBilinForm (Fin n) ℝ).Nondegenerate := by
  cases n with
  | zero =>
    have : Subsingleton (sl (Fin 0) ℝ) := inferInstance
    exact ⟨fun X _ ↦ Subsingleton.elim X 0, fun Y _ ↦ Subsingleton.elim Y 0⟩
  | succ m =>
    refine traceBilinForm_nondegenerate (Fin (m + 1)) ℝ ?_
    rw [Fintype.card_fin]
    exact isUnit_iff_ne_zero.mpr ((Nat.cast_ne_zero (R := ℝ)).mpr (Nat.succ_ne_zero m))

/-- The Killing form of `sl (Fin n) ℝ` equals `2 * n` times the normalized trace form
`traceBilinForm (Fin n) ℝ`. -/
theorem killingForm_eq_two_mul_dim_mul_traceBilinForm (n : ℕ) :
    killingForm ℝ (sl (Fin n) ℝ) = (2 * (n : ℝ)) • traceBilinForm (Fin n) ℝ := by
  simpa only [Fintype.card_fin] using killingForm_eq_smul_traceBilinForm (Fin n) ℝ

/-- The real special linear Lie algebra `sl (Fin n) ℝ` has a nondegenerate Killing form
(`LieAlgebra.IsKilling`) for every `n : ℕ`. -/
theorem sl_isKilling (n : ℕ) : LieAlgebra.IsKilling ℝ (sl (Fin n) ℝ) := by
  refine TauCeti.isKilling_of_killingForm_nondegenerate ℝ (sl (Fin n) ℝ) ?_
  cases n with
  | zero =>
    have : Subsingleton (sl (Fin 0) ℝ) := inferInstance
    exact ⟨fun X _ ↦ Subsingleton.elim X 0, fun Y _ ↦ Subsingleton.elim Y 0⟩
  | succ m =>
    rw [killingForm_eq_two_mul_dim_mul_traceBilinForm]
    have hnd := traceBilinForm_fin_nondegenerate (m + 1)
    have hc : (2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := ne_of_gt (by positivity)
    refine ⟨fun X hX ↦ hnd.1 X fun Y ↦ ?_, fun Y hY ↦ hnd.2 Y fun X ↦ ?_⟩
    · exact mul_left_cancel₀ hc (by simpa using hX Y)
    · exact mul_left_cancel₀ hc (by simpa using hY X)

section Conj

private lemma coe_mul_coe_inv {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    (g : Matrix (Fin n) (Fin n) ℝ) *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  (Matrix.SpecialLinearGroup.coe_mul g g⁻¹).symm.trans
    (by rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one])

private lemma coe_inv_mul_coe {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
        (g : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  (Matrix.SpecialLinearGroup.coe_mul g⁻¹ g).symm.trans
    (by rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one])

private lemma conj_mul_conj_eq {R : Type*} [Ring R] {a b : R} (x y : R)
    (hba : b * a = 1) : (a * x * b) * (a * y * b) = a * (x * y) * b := by
  calc
    (a * x * b) * (a * y * b) = a * (x * ((b * a) * y)) * b := by simp only [mul_assoc]
    _ = a * (x * y) * b := by rw [hba, one_mul]

/-- Conjugation by a special linear matrix preserves tracelessness. -/
theorem conj_mem_sl {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ sl (Fin n) ℝ) :
    (g : Matrix (Fin n) (Fin n) ℝ) * X *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ∈
      sl (Fin n) ℝ := by
  rw [mem_sl_iff, Matrix.trace_mul_comm, ← Matrix.mul_assoc, coe_inv_mul_coe, Matrix.one_mul]
  exact mem_sl_iff.mp hX

/-- Conjugation by `g : SL(n, ℝ)` as a Lie algebra automorphism of `sl (Fin n) ℝ`. -/
def conjLieEquiv {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    sl (Fin n) ℝ ≃ₗ⁅ℝ⁆ sl (Fin n) ℝ where
  toFun X :=
    ⟨(g : Matrix (Fin n) (Fin n) ℝ) * X *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ),
      conj_mem_sl g X.2⟩
  invFun X :=
    ⟨((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
        (g : Matrix (Fin n) (Fin n) ℝ),
      by simpa only [inv_inv] using conj_mem_sl g⁻¹ X.2⟩
  left_inv X := Subtype.ext <| by
    calc
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          ((g : Matrix (Fin n) (Fin n) ℝ) * X.1 *
            ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) *
          (g : Matrix (Fin n) (Fin n) ℝ)
        = (((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            (g : Matrix (Fin n) (Fin n) ℝ)) * X.1 *
          (((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            (g : Matrix (Fin n) (Fin n) ℝ)) := by simp only [mul_assoc]
      _ = X.1 := by rw [coe_inv_mul_coe, one_mul, mul_one]
  right_inv X := Subtype.ext <| by
    calc
      (g : Matrix (Fin n) (Fin n) ℝ) *
          (((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X.1 *
            (g : Matrix (Fin n) (Fin n) ℝ)) *
          ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        = ((g : Matrix (Fin n) (Fin n) ℝ) *
            ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) * X.1 *
          ((g : Matrix (Fin n) (Fin n) ℝ) *
            ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
            simp only [mul_assoc]
      _ = X.1 := by rw [coe_mul_coe_inv, one_mul, mul_one]
  map_add' X Y := Subtype.ext (by simp only [AddMemClass.coe_add, Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by
    simp only [SetLike.val_smul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul])
  map_lie' {X Y} := by
    apply Subtype.ext
    simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.mul_sub,
      Matrix.sub_mul]
    rw [conj_mul_conj_eq X.1 Y.1 (coe_inv_mul_coe g),
      conj_mul_conj_eq Y.1 X.1 (coe_inv_mul_coe g)]

@[simp, grind =]
theorem coe_conjLieEquiv {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ) (X : sl (Fin n) ℝ) :
    (conjLieEquiv g X : Matrix (Fin n) (Fin n) ℝ) =
      (g : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by rfl

@[simp]
theorem conjLieEquiv_one {n : ℕ} :
    conjLieEquiv (1 : Matrix.SpecialLinearGroup (Fin n) ℝ) = LieEquiv.refl := by
  ext X i j
  simp

@[simp]
theorem conjLieEquiv_symm {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    (conjLieEquiv g).symm = conjLieEquiv g⁻¹ := by
  apply LieEquiv.ext
  intro X
  apply Subtype.ext
  change ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
      (g : Matrix (Fin n) (Fin n) ℝ) =
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
      (((g⁻¹)⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  rw [inv_inv]

/-- **Adjoint invariance of `traceBilinForm`**: conjugation by `g : SL(n, ℝ)` preserves
`traceBilinForm (Fin n) ℝ`. -/
theorem ad_conj_traceBilinForm {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ)
    (X Y : sl (Fin n) ℝ) :
    traceBilinForm (Fin n) ℝ (conjLieEquiv g X) (conjLieEquiv g Y) =
      traceBilinForm (Fin n) ℝ X Y := by
  rw [traceBilinForm_apply, traceBilinForm_apply, coe_conjLieEquiv, coe_conjLieEquiv,
    conj_mul_conj_eq X.1 Y.1 (coe_inv_mul_coe g), Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    coe_inv_mul_coe, Matrix.one_mul]

end Conj

/-- Counterexample showing that nondegeneracy of the Killing form of a real Lie algebra does not
imply simplicity: the direct product `sl (Fin 2) ℝ × sl (Fin 2) ℝ` has a nondegenerate Killing
form, yet is not simple because its first-projection kernel is a nonzero proper Lie ideal. -/
theorem killingForm_sl2_prod_nondegenerate_and_not_isSimple :
    (killingForm ℝ (sl (Fin 2) ℝ × sl (Fin 2) ℝ)).Nondegenerate ∧
      ¬ LieAlgebra.IsSimple ℝ (sl (Fin 2) ℝ × sl (Fin 2) ℝ) := by
  have hnd2 : (killingForm ℝ (sl (Fin 2) ℝ)).Nondegenerate :=
    (sl_isKilling 2).killingForm_nondegenerate
  refine ⟨⟨fun x hx ↦ Prod.ext (hnd2.1 x.1 fun y ↦ ?_) (hnd2.1 x.2 fun y ↦ ?_),
      fun y hy ↦ Prod.ext (hnd2.2 y.1 fun x ↦ ?_) (hnd2.2 y.2 fun x ↦ ?_)⟩, ?_⟩
  · simpa [LieAlgebra.killingForm_prod_apply] using hx (y, 0)
  · simpa [LieAlgebra.killingForm_prod_apply] using hx (0, y)
  · simpa [LieAlgebra.killingForm_prod_apply] using hy (x, 0)
  · simpa [LieAlgebra.killingForm_prod_apply] using hy (0, x)
  · intro hS
    let I : LieIdeal ℝ (sl (Fin 2) ℝ × sl (Fin 2) ℝ) :=
      { Submodule.comap (LinearMap.fst ℝ (sl (Fin 2) ℝ) (sl (Fin 2) ℝ)) ⊥ with
        lie_mem := fun {x y} hy ↦ by
          change (⁅x, y⁆).1 = 0
          have hy0 : y.1 = 0 := hy
          simp [hy0] }
    have hE : (single (0 : Fin 2) 1 (by decide) (1 : ℝ) : sl (Fin 2) ℝ) ≠ 0 := by
      intro h0
      have h01 := congrFun (congrFun (congrArg Subtype.val h0) 0) 1
      simp at h01
    rcases hS.eq_bot_or_eq_top I with hbot | htop
    · have hmem : ((0 : sl (Fin 2) ℝ), single (0 : Fin 2) 1 (by decide) (1 : ℝ)) ∈ I := by
        change (0 : sl (Fin 2) ℝ) = 0; rfl
      rw [hbot, LieSubmodule.mem_bot] at hmem
      exact hE (congrArg Prod.snd hmem)
    · have hmem : (single (0 : Fin 2) 1 (by decide) (1 : ℝ), (0 : sl (Fin 2) ℝ)) ∈ I := by
        rw [htop]; trivial
      exact hE hmem

end SlKilling

/-! ## 2. Lie algebra of `SL(n, ℝ)` and left-invariant vector fields -/

section SlGroup

open Matrix Matrix.SpecialLinearGroup Manifold LieAlgebra.SpecialLinear

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private def toGLSmoothHom (n : ℕ) :
    ContMDiffMonoidMorphism 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (SpecialLinearGroup (Fin n) ℝ) (GL (Fin n) ℝ) where
  toMonoidHom := SpecialLinearGroup.toGL
  contMDiff_toFun := SpecialLinearGroup.contMDiff_toGL

private lemma mvfderiv_subtypeVal_one_eq_groupLieAlgebraMap (n : ℕ)
    (v : GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
        (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 v =
      (toGLSmoothHom n).toMonoidHom.groupLieAlgebraMap
        𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) v := by
  have hcomp_fun :
      (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) =
        (Units.val : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) ∘ SpecialLinearGroup.toGL :=
    funext fun A ↦ (SpecialLinearGroup.coe_GL_coe_matrix A).symm
  have hval : MDifferentiableAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (Units.val : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) 1 :=
    ((Units.contMDiff_val (n := ∞)).mdifferentiable (by simp)).mdifferentiableAt
  have hgl : MDifferentiableAt 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) ℝ → GL (Fin n) ℝ) 1 :=
    ((contMDiff_toGL (n := Fin n) (𝕜 := ℝ) (k := ∞)).mdifferentiable (by simp)).mdifferentiableAt
  have hcomp := mvfderiv_comp_apply_of_eq (1 : SpecialLinearGroup (Fin n) ℝ) hval hgl
    (map_one SpecialLinearGroup.toGL) v
  have h1 : mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
      (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 v =
      mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
        ((Units.val : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) ∘ SpecialLinearGroup.toGL) 1 v := by
    rw [hcomp_fun]
  have h3 : mvfderiv 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (Units.val : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) 1
      (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
        SpecialLinearGroup.toGL 1 v) =
      mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
        SpecialLinearGroup.toGL 1 v := by
    rw [Units.mvfderiv_val (1 : GL (Fin n) ℝ)]
    rfl
  have h4 : mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      SpecialLinearGroup.toGL 1 v =
      (toGLSmoothHom n).toMonoidHom.groupLieAlgebraMap
        𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) v :=
    ((toGLSmoothHom n).toMonoidHom.groupLieAlgebraMap_apply
      𝓘(ℝ, Model (Fin n) ℝ) (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) v).symm
  exact h1.trans (hcomp.trans (h3.trans h4))

/-- The canonical Lie algebra isomorphism between the tangent Lie algebra of `SL(n, ℝ)` at the
identity and `sl (Fin n) ℝ`, given by the differential of the matrix inclusion at `1`. -/
noncomputable def groupLieAlgebraEquivSl (n : ℕ) :
    GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ) ≃ₗ⁅ℝ⁆
      sl (Fin n) ℝ :=
  { LinearEquiv.ofBijective
      ({ toFun := fun v ↦
          ⟨mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
              (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 v, by
            rw [mem_sl_iff]
            have hmem : mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
                (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 v ∈
                (Matrix.traceLinearMap (Fin n) ℝ ℝ).ker := by
              rw [← range_mvfderiv_subtypeVal_one]
              exact ⟨v, rfl⟩
            exact LinearMap.mem_ker.mp hmem⟩
         map_add' := fun v w ↦ Subtype.ext (map_add _ v w)
         map_smul' := fun c v ↦ Subtype.ext (map_smul _ c v) } :
          GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ) →ₗ[ℝ]
            sl (Fin n) ℝ)
      ⟨fun v w hvw ↦ by
        have hv : mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
            (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 v =
            mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
            (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 w :=
          congrArg Subtype.val hvw
        exact (TauCeti.injective_mvfderiv_iff.mpr
          ((isSmoothEmbedding_subtypeVal (n := Fin n) (𝕜 := ℝ)).1.mfderiv_injective
            (by simp) 1)) hv,
      fun X ↦ by
        have hmem : (X : Matrix (Fin n) (Fin n) ℝ) ∈
            (mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
              (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1).range := by
          rw [range_mvfderiv_subtypeVal_one, LinearMap.mem_ker]
          exact mem_sl_iff.mp X.2
        obtain ⟨v, hv⟩ := hmem
        exact ⟨v, Subtype.ext hv⟩⟩ with
    map_lie' := fun {v w} ↦ by
      apply Subtype.ext
      change mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
          (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 ⁅v, w⁆ =
        mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
            (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 v *
          mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
            (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 w -
          mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
            (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 w *
          mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
            (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 v
      rw [mvfderiv_subtypeVal_one_eq_groupLieAlgebraMap,
        mvfderiv_subtypeVal_one_eq_groupLieAlgebraMap,
        mvfderiv_subtypeVal_one_eq_groupLieAlgebraMap,
        (toGLSmoothHom n).groupLieAlgebraMap_lie v w]
      exact TauCeti.Lie.groupLieAlgebra_units_ad_apply _ _ }

theorem groupLieAlgebraEquivSl_def (n : ℕ)
    (v : GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    (groupLieAlgebraEquivSl n v : Matrix (Fin n) (Fin n) ℝ) =
      mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
        (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 v := by
  rfl

@[simp, grind =]
theorem coe_groupLieAlgebraEquivSl_apply (n : ℕ)
    (v : GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    (groupLieAlgebraEquivSl n v : Matrix (Fin n) (Fin n) ℝ) =
      mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
        (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 v := by
  rfl

theorem coe_groupLieAlgebraEquivSl_symm_apply (n : ℕ) (X : sl (Fin n) ℝ) :
    mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
        (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1
        ((groupLieAlgebraEquivSl n).symm X) = (X : Matrix (Fin n) (Fin n) ℝ) := by
  rw [← coe_groupLieAlgebraEquivSl_apply, LieEquiv.apply_symm_apply]

/-- For a left-invariant vector field on `SL(n, ℝ)` generated by `v`, the differential of the
matrix inclusion at `x` acts by left matrix multiplication `x * v`. -/
theorem coe_mfderiv_subtypeVal_mulInvariantVectorField (n : ℕ)
    (v : GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ))
    (x : SpecialLinearGroup (Fin n) ℝ) :
    NormedSpace.fromTangentSpace (x : Matrix (Fin n) (Fin n) ℝ)
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
          (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) x
          (mulInvariantVectorField v x)) =
      (x : Matrix (Fin n) (Fin n) ℝ) * (groupLieAlgebraEquivSl n v : Matrix (Fin n) (Fin n) ℝ) := by
  have h1 : NormedSpace.fromTangentSpace (x : Matrix (Fin n) (Fin n) ℝ)
      (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
        (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) x
        (mulInvariantVectorField v x)) =
      mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
        (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) x
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (x * ·) 1 v) := by
    rw [GroupLieAlgebra.mulInvariantVectorField_apply]
    exact (mvfderiv_apply_eq_mfderiv_apply _ x _).symm
  have hval_x : MDifferentiableAt 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) x :=
    ((contMDiff_subtypeVal (n := Fin n) (𝕜 := ℝ) (k := ∞)).mdifferentiable
      (by simp)).mdifferentiableAt
  have hmul_1 : MDifferentiableAt 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ)
      (fun A : SpecialLinearGroup (Fin n) ℝ ↦ x * A) 1 :=
    ((contMDiff_mul_left (n := ∞) (a := x)).mdifferentiable (by simp)).mdifferentiableAt
  have hcomp := mvfderiv_comp_apply_of_eq (I := 𝓘(ℝ, Model (Fin n) ℝ))
    (I' := 𝓘(ℝ, Model (Fin n) ℝ)) (F := Matrix (Fin n) (Fin n) ℝ) 1
    (by simpa [mul_one] using hval_x) hmul_1 (mul_one x) v
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) (x : Matrix (Fin n) (Fin n) ℝ)
  have hfun : (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) ∘
      (fun A : SpecialLinearGroup (Fin n) ℝ ↦ x * A) =
      L ∘ (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) := by
    funext A
    simp [L, Matrix.SpecialLinearGroup.coe_mul]
  have hval_1 : MDifferentiableAt 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) 1 :=
    ((contMDiff_subtypeVal (n := Fin n) (𝕜 := ℝ) (k := ∞)).mdifferentiable
      (by simp)).mdifferentiableAt
  have h3 : mvfderiv 𝓘(ℝ, Model (Fin n) ℝ)
      ((fun A : SpecialLinearGroup (Fin n) ℝ ↦ (A : Matrix (Fin n) (Fin n) ℝ)) ∘
        (fun A : SpecialLinearGroup (Fin n) ℝ ↦ x * A)) 1 v =
      (x : Matrix (Fin n) (Fin n) ℝ) *
        (groupLieAlgebraEquivSl n v : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hfun, L.mvfderiv_comp_apply hval_1 v, ← coe_groupLieAlgebraEquivSl_apply]
    exact ContinuousLinearMap.mul_apply' ℝ (Matrix (Fin n) (Fin n) ℝ) _ _
  exact h1.trans (hcomp.symm.trans h3)

/-- Under `groupLieAlgebraEquivSl`, the group adjoint action `Ad_g` on `T₁ SL(n, ℝ)` is matrix
conjugation `X ↦ g * X * g⁻¹`. -/
theorem groupLieAlgebraEquivSl_adjointContinuousLinearMap (n : ℕ)
    (g : SpecialLinearGroup (Fin n) ℝ)
    (v : GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    (groupLieAlgebraEquivSl n
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, Model (Fin n) ℝ)) g v) :
        Matrix (Fin n) (Fin n) ℝ) =
      (g : Matrix (Fin n) (Fin n) ℝ) *
        (groupLieAlgebraEquivSl n v : Matrix (Fin n) (Fin n) ℝ) *
        ((g⁻¹ : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
  let vMat : Matrix (Fin n) (Fin n) ℝ :=
    (toGLSmoothHom n).toMonoidHom.groupLieAlgebraMap
      𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) v
  have hlhs := mvfderiv_subtypeVal_one_eq_groupLieAlgebraMap n
    (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, Model (Fin n) ℝ)) g v)
  have hnat := (toGLSmoothHom n).toMonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap
    (J := 𝓘(ℝ, Model (Fin n) ℝ)) (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) g v
  have h_units := TauCeti.Lie.tangentAd_units
    (R := Matrix (Fin n) (Fin n) ℝ) (SpecialLinearGroup.toGL g) vMat
  have h_ad : (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
      (SpecialLinearGroup.toGL g) (vMat : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
        (GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) =
      (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
        (SpecialLinearGroup.toGL g) (vMat : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
        (GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) :=
    congrArg (fun x : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) ↦
      (x : Matrix (Fin n) (Fin n) ℝ)) (TauCeti.Lie.tangentAd_apply _ _)
  have hrhs := mvfderiv_subtypeVal_one_eq_groupLieAlgebraMap n v
  have hinv_gl : (((SpecialLinearGroup.toGL g)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      ((g⁻¹ : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← map_inv SpecialLinearGroup.toGL, SpecialLinearGroup.coe_GL_coe_matrix]
  have h1 : (groupLieAlgebraEquivSl n
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, Model (Fin n) ℝ)) g v) :
        Matrix (Fin n) (Fin n) ℝ) =
      TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
        (SpecialLinearGroup.toGL g) (vMat : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
        (GL (Fin n) ℝ)) :=
    hlhs.trans (congrArg (fun x : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (GL (Fin n) ℝ) ↦ (x : Matrix (Fin n) (Fin n) ℝ)) hnat)
  have h2 : (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
        (SpecialLinearGroup.toGL g) (vMat : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
        (GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) =
      (SpecialLinearGroup.toGL g : Matrix (Fin n) (Fin n) ℝ) * vMat *
        (((SpecialLinearGroup.toGL g)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
    h_ad.symm.trans h_units
  have h3 : (SpecialLinearGroup.toGL g : Matrix (Fin n) (Fin n) ℝ) * vMat *
        (((SpecialLinearGroup.toGL g)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (g : Matrix (Fin n) (Fin n) ℝ) *
        (groupLieAlgebraEquivSl n v : Matrix (Fin n) (Fin n) ℝ) *
        ((g⁻¹ : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    rw [SpecialLinearGroup.coe_GL_coe_matrix, hinv_gl, coe_groupLieAlgebraEquivSl_apply, hrhs]
  exact h1.trans (h2.trans h3)

/-- Bundled version of `groupLieAlgebraEquivSl_adjointContinuousLinearMap` using
`LieAlgebra.SpecialLinear.conjLieEquiv`. -/
theorem groupLieAlgebraEquivSl_adjointContinuousLinearMap_eq (n : ℕ)
    (g : SpecialLinearGroup (Fin n) ℝ)
    (v : GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    groupLieAlgebraEquivSl n
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, Model (Fin n) ℝ)) g v) =
      conjLieEquiv g (groupLieAlgebraEquivSl n v) :=
  Subtype.ext (groupLieAlgebraEquivSl_adjointContinuousLinearMap n g v)

/-! ## 3. Bi-invariant Killing-induced ambient metric on `SL(n, ℝ)` -/

/-- The trace bilinear form on `sl (Fin n) ℝ` transported to `T₁ SL(n, ℝ)` as a continuous
symmetric nondegenerate bilinear form. -/
noncomputable def slIdentityBilinForm (n : ℕ) :
    TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) (1 : SpecialLinearGroup (Fin n) ℝ) →L[ℝ]
      TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) (1 : SpecialLinearGroup (Fin n) ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        ((traceBilinForm (Fin n) ℝ).comp (groupLieAlgebraEquivSl n).toLinearMap
          (groupLieAlgebraEquivSl n).toLinearMap v)
      map_add' := fun v w ↦ by ext u; simp
      map_smul' := fun c v ↦ by ext u; simp }

theorem slIdentityBilinForm_def (n : ℕ) (v w :
    TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) (1 : SpecialLinearGroup (Fin n) ℝ)) :
    slIdentityBilinForm n v w =
      traceBilinForm (Fin n) ℝ (groupLieAlgebraEquivSl n v) (groupLieAlgebraEquivSl n w) := by rfl

@[simp, grind =]
theorem slIdentityBilinForm_apply (n : ℕ)
    (v w : GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    slIdentityBilinForm n v w =
      traceBilinForm (Fin n) ℝ (groupLieAlgebraEquivSl n v) (groupLieAlgebraEquivSl n w) := by rfl

/-- `slIdentityBilinForm n` is symmetric. -/
theorem slIdentityBilinForm_isSymm (n : ℕ) : (slIdentityBilinForm n).toBilinForm.IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, slIdentityBilinForm_apply]
  exact (traceBilinForm_isSymm (Fin n) ℝ).eq _ _

/-- `slIdentityBilinForm n` is nondegenerate. -/
theorem slIdentityBilinForm_nondegenerate (n : ℕ) :
    (slIdentityBilinForm n).toBilinForm.Nondegenerate := by
  have hcongr : (slIdentityBilinForm n).toBilinForm =
      LinearMap.BilinForm.congr (groupLieAlgebraEquivSl n).toLinearEquiv.symm
        (traceBilinForm (Fin n) ℝ) := by
    ext v w
    simp [slIdentityBilinForm_apply]
  rw [hcongr]
  exact (traceBilinForm_fin_nondegenerate n).congr _

/-- The smooth bi-invariant nondegenerate ambient metric on `SL(n, ℝ)` induced by the normalized
Killing form `traceBilinForm (Fin n) ℝ` (i.e. `B = (2n)⁻¹ κ`). -/
noncomputable def slAmbientMetric (n : ℕ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Model (Fin n) ℝ)) (M := SpecialLinearGroup (Fin n) ℝ) :=
  TauCeti.Manifold.leftInvariantNondegenerateMetric
    (slIdentityBilinForm n) (slIdentityBilinForm_isSymm n) (slIdentityBilinForm_nondegenerate n)

theorem slAmbientMetric_def (n : ℕ) :
    slAmbientMetric n = TauCeti.Manifold.leftInvariantNondegenerateMetric
      (slIdentityBilinForm n) (slIdentityBilinForm_isSymm n)
      (slIdentityBilinForm_nondegenerate n) := by rfl

@[simp]
theorem slAmbientMetric_one (n : ℕ) : slAmbientMetric n 1 = slIdentityBilinForm n :=
  TauCeti.Manifold.leftInvariantNondegenerateMetric_one
    (slIdentityBilinForm n) (slIdentityBilinForm_isSymm n) (slIdentityBilinForm_nondegenerate n)

@[simp]
theorem slAmbientMetric_mulInvariantVectorField (n : ℕ) (x : SpecialLinearGroup (Fin n) ℝ)
    (v w : GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    slAmbientMetric n x (mulInvariantVectorField v x) (mulInvariantVectorField w x) =
      traceBilinForm (Fin n) ℝ (groupLieAlgebraEquivSl n v) (groupLieAlgebraEquivSl n w) := by
  rw [slAmbientMetric_def,
    TauCeti.Manifold.leftInvariantNondegenerateMetric_mulInvariantVectorField,
    slIdentityBilinForm_apply]

/-- Left translations preserve `slAmbientMetric n`. -/
theorem slAmbientMetric_mfderiv_mul_left (n : ℕ) (g x : SpecialLinearGroup (Fin n) ℝ)
    (v w : TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x) :
    slAmbientMetric n (g * x)
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (g * ·) x v)
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (g * ·) x w) =
      slAmbientMetric n x v w :=
  TauCeti.Manifold.leftInvariantNondegenerateMetric_mfderiv_mul_left
    (slIdentityBilinForm n) (slIdentityBilinForm_isSymm n) (slIdentityBilinForm_nondegenerate n)
    g x v w

/-- Right translations preserve `slAmbientMetric n` (by `Ad`-invariance of `traceBilinForm`). -/
theorem slAmbientMetric_mfderiv_mul_right (n : ℕ) (g x : SpecialLinearGroup (Fin n) ℝ)
    (v w : TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x) :
    slAmbientMetric n (x * g)
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (· * g) x v)
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (· * g) x w) =
      slAmbientMetric n x v w := by
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  obtain ⟨c, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
  rw [TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField,
    TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField,
    slAmbientMetric_mulInvariantVectorField, slAmbientMetric_mulInvariantVectorField,
    groupLieAlgebraEquivSl_adjointContinuousLinearMap_eq,
    groupLieAlgebraEquivSl_adjointContinuousLinearMap_eq,
    ad_conj_traceBilinForm]

/-- `slAmbientMetric n` is **bi-invariant**: both left and right translations preserve it. -/
theorem slAmbientMetric_biInvariant (n : ℕ) (g x : SpecialLinearGroup (Fin n) ℝ)
    (v w : TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x) :
    slAmbientMetric n (g * x)
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (g * ·) x v)
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (g * ·) x w) =
      slAmbientMetric n x v w ∧
    slAmbientMetric n (x * g)
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (· * g) x v)
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (· * g) x w) =
      slAmbientMetric n x v w :=
  ⟨slAmbientMetric_mfderiv_mul_left n g x v w, slAmbientMetric_mfderiv_mul_right n g x v w⟩

end SlGroup

/-! ## 4. Momentum functions on the cotangent bundle -/

section Momentum

open Bundle TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **momentum function** `P_V : T*M → ℝ` associated to a vector field `V` on `M`, defined
at `(q, λ) ∈ T*M` by `P_V(q; λ) = λ(V(q))`. -/
def momentumFun (V : (x : M) → TangentSpace I x) (z : CotangentBundle I M) : ℝ :=
  z.2 (V z.proj)

theorem momentumFun_def (V : (x : M) → TangentSpace I x) :
    momentumFun V = fun z : CotangentBundle I M ↦ z.2 (V z.proj) := by rfl

@[simp, grind =]
theorem momentumFun_apply (V : (x : M) → TangentSpace I x) (z : CotangentBundle I M) :
    momentumFun V z = z.2 (V z.proj) := by rfl

@[simp]
theorem momentumFun_zero :
    momentumFun (I := I) (M := M) (0 : (x : M) → TangentSpace I x) = 0 := by
  funext z; simp

@[simp]
theorem momentumFun_add (V W : (x : M) → TangentSpace I x) :
    momentumFun (V + W) = momentumFun V + momentumFun W := by
  funext z; simp

@[simp]
theorem momentumFun_smul (c : ℝ) (V : (x : M) → TangentSpace I x) :
    momentumFun (c • V) = c • momentumFun V := by
  funext z; simp

@[simp]
theorem momentumFun_neg (V : (x : M) → TangentSpace I x) :
    momentumFun (-V) = -momentumFun V := by
  funext z; simp

@[simp]
theorem momentumFun_sub (V W : (x : M) → TangentSpace I x) :
    momentumFun (V - W) = momentumFun V - momentumFun W := by
  funext z; simp

theorem momentumFun_fun_smul (f : M → ℝ) (V : (x : M) → TangentSpace I x)
    (z : CotangentBundle I M) :
    momentumFun (fun x ↦ f x • V x) z = f z.proj * momentumFun V z := by
  simp

/-- If `V` is a `C^k` vector field on a `C^(k+1)` manifold `M`, then its momentum function
`P_V : T*M → ℝ` is `C^k`. -/
theorem contMDiff_momentumFun {k : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (k + 1) M]
    {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent k (fun x : M ↦ (V x : TangentBundle I M))) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) k (momentumFun V) := by
  have _ : ContMDiffVectorBundle k E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have h : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ)) k
      (fun z : CotangentBundle I M ↦
        (TotalSpace.mk' ℝ z.proj (z.2 (V z.proj)) : TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
    (contMDiff_id (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (M := CotangentBundle I M)).clm_bundle_apply
      (E₂ := Bundle.Trivial M ℝ) (hV.comp (Bundle.contMDiff_proj _))
  intro z
  exact (contMDiffAt_totalSpace_iff.1 (h z)).2

end Momentum

/-! ## 5. Index of a nondegenerate metric on a subspace -/

section SubspaceIndex

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **index** of a bilinear form `B` on a subspace `D ≤ V`, defined as the negative index of
inertia `sigNeg` of the restricted quadratic form `(B.restrict D).toQuadraticMap`. -/
noncomputable def subspaceIndex (B : LinearMap.BilinForm ℝ V) (D : Submodule ℝ V) : ℕ :=
  sigNeg (B.restrict D).toQuadraticMap

theorem subspaceIndex_def (B : LinearMap.BilinForm ℝ V) (D : Submodule ℝ V) :
    subspaceIndex B D = sigNeg (B.restrict D).toQuadraticMap := by rfl

/-- If a finite-dimensional subspace `D ≤ V` splits as `IsCompl P N` inside `D`, with `B`
positive semidefinite on `P` and negative definite on `N`, then `subspaceIndex B D` equals
`Module.finrank ℝ N`. -/
theorem subspaceIndex_eq_finrank_of_isCompl (B : LinearMap.BilinForm ℝ V)
    {D : Submodule ℝ V} [FiniteDimensional ℝ D] {P N : Submodule ℝ D} (hPN : IsCompl P N)
    (hP : ∀ x ∈ P, 0 ≤ B x.1 x.1) (hN : ∀ x ∈ N, x ≠ 0 → B x.1 x.1 < 0) :
    subspaceIndex B D = Module.finrank ℝ N := by
  rw [subspaceIndex_def]
  refine QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef (B.restrict D).toQuadraticMap
    hPN.symm ?_ ?_
  · rintro ⟨x, hx⟩ hx0
    change 0 < -B x.1 x.1
    exact neg_pos.mpr (hN x hx (fun hx' ↦ hx0 (Subtype.ext hx')))
  · intro x hx
    change 0 ≤ B x.1 x.1
    exact hP x hx

/-- Ambient-submodule version of `subspaceIndex_eq_finrank_of_isCompl`: if `D = P ⊔ N` with
`Disjoint P N`, `B` is positive semidefinite on `P` and negative definite on `N`, then
`subspaceIndex B D = Module.finrank ℝ N`. -/
theorem subspaceIndex_eq_finrank_of_disjoint_of_sup_eq (B : LinearMap.BilinForm ℝ V)
    {D P N : Submodule ℝ V} [FiniteDimensional ℝ D] (hPD : P ≤ D) (hND : N ≤ D)
    (hdisj : Disjoint P N) (hsup : P ⊔ N = D)
    (hP : ∀ x ∈ P, 0 ≤ B x x) (hN : ∀ x ∈ N, x ≠ 0 → B x x < 0) :
    subspaceIndex B D = Module.finrank ℝ N := by
  let P' : Submodule ℝ D := P.comap D.subtype
  let N' : Submodule ℝ D := N.comap D.subtype
  have hcompl : IsCompl P' N' := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      ext ⟨x, hx⟩
      simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.subtype_apply,
        Submodule.mem_bot, P', N']
      exact ⟨fun ⟨hxP, hxN⟩ ↦ Subtype.ext ((Submodule.mem_bot ℝ).mp (hdisj.le_bot ⟨hxP, hxN⟩)),
        fun h ↦ by obtain rfl : x = 0 := congrArg Subtype.val h; exact ⟨zero_mem _, zero_mem _⟩⟩
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x, hx⟩ _
      rw [← hsup] at hx
      obtain ⟨p, hp, n, hn, rfl⟩ := Submodule.mem_sup.mp hx
      exact Submodule.add_mem_sup
        (show (⟨p, hPD hp⟩ : D) ∈ P' from hp)
        (show (⟨n, hND hn⟩ : D) ∈ N' from hn)
  have hidx := subspaceIndex_eq_finrank_of_isCompl B hcompl
    (fun x hx ↦ hP x.1 hx) (fun x hx hx0 ↦ hN x.1 hx (fun h ↦ hx0 (Subtype.ext h)))
  have hrank : Module.finrank ℝ N' = Module.finrank ℝ N := by
    refine LinearEquiv.finrank_eq ?_
    exact
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, hND x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  exact hidx.trans hrank

end SubspaceIndex

end Papers.arxiv_2410_15478
