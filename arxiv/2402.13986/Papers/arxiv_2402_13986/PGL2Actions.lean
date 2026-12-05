module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon Códamo, Plamen Koshlukov, "WEAK
   $G$-IDENTITIES FOR THE PAIR $(M_2( \mathbb{C}),sl_2( \mathbb{C}))$", arXiv:2402.13986,
   https://arxiv.org/abs/2402.13986, DOI: https://doi.org/10.1007/s10468-024-10309-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.Algebra.Lie.GeneralLinear.Finrank
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# Projective General Linear Actions on $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$

This module formalizes the conjugation actions of $\mathrm{PGL}_2(\mathbb{C})$ on the associative
matrix algebra $M_2(\mathbb{C})$ and the traceless Lie algebra $\mathfrak{sl}_2(\mathbb{C})$, the
Skolem–Noether isomorphism
$\mathrm{PGL}_2(\mathbb{C}) \simeq \mathrm{Aut}_{\mathbb{C}}(M_2(\mathbb{C}))$, the standard basis
of $\mathfrak{sl}_2(\mathbb{C})$, and the canonical faithful actions and conjugacy normal forms for
the cyclic groups $\mathbb{Z}_n$ ($n \ge 2$) and dihedral groups $D_n$ ($n \ge 3$).

## Main declarations

- `pglConjHom`, `pglConjAut`, `pglConjHom_bijective`, `pglEquivAut`:
  conjugation action of $\mathrm{PGL}_2(\mathbb{C})$ on $M_2(\mathbb{C})$ and Skolem–Noether
  isomorphism.
- `pglAdjointLieEquiv`, `pglAdjointHom`, `pglAdjointHom_injective`:
  induced faithful action of $\mathrm{PGL}_2(\mathbb{C})$ on $\mathfrak{sl}_2(\mathbb{C})$.
- `sl2StdBasis`, `sl2StdBasis_repr`:
  standard basis $(e_{11} - e_{22}, e_{12}, e_{21})$ of $\mathfrak{sl}_2(\mathbb{C})$.
- `cyclicGenMatrix`, `cyclicPGLAction`, `cyclicPGLAction_injective`,
  `pglConjHom_cyclicPGLAction_ofAdd_one`, `exists_conj_eq_cyclicPGLAction`:
  canonical faithful cyclic action on $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$ and
  conjugacy normal form.
- `dihedralReflMatrix`, `dihedralPGLAction`, `dihedralPGLAction_injective`,
  `pglConjHom_dihedralPGLAction_r_one`, `pglConjHom_dihedralPGLAction_sr_zero`,
  `exists_conj_eq_dihedralPGLAction`: canonical faithful dihedral action on
  $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$ and conjugacy normal form.

## Source correspondence

- Preliminaries, Lemma 1, Section 2, and Section 3 (`arXiv:2402.13986v1`).
-/

@[expose] public section

open scoped MatrixGroups

namespace Papers.arxiv_2402_13986

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Conjugation Action of $\mathrm{PGL}_2(\mathbb{C})$ and Skolem–Noether -/

section PGL2Conjugation

/-- Conjugation by an invertible $2 \times 2$ complex matrix as a $\mathbb{C}$-algebra
automorphism of $M_2(\mathbb{C})$. -/
noncomputable def gl2ConjAut :
    GL (Fin 2) ℂ →* (Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :=
  (MulSemiringAction.toAlgAut (ConjAct (GL (Fin 2) ℂ)) ℂ (Matrix (Fin 2) (Fin 2) ℂ)).comp
    ConjAct.toConjAct.toMonoidHom

/-- Defining formula for `gl2ConjAut`. -/
theorem gl2ConjAut_def :
    gl2ConjAut =
      (MulSemiringAction.toAlgAut (ConjAct (GL (Fin 2) ℂ)) ℂ (Matrix (Fin 2) (Fin 2) ℂ)).comp
        ConjAct.toConjAct.toMonoidHom := rfl

@[simp, grind =]
theorem gl2ConjAut_apply (B : GL (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    gl2ConjAut B X = (B : Matrix (Fin 2) (Fin 2) ℂ) * X * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [gl2ConjAut, ConjAct.units_smul_def]

/-- Scalar invertible matrices act trivially under conjugation on $M_2(\mathbb{C})$. -/
theorem gl2ConjAut_comp_scalar :
    gl2ConjAut.comp (GeneralLinearGroup.scalar (Fin 2)) = 1 := by
  ext u X i j
  rw [MonoidHom.comp_apply, gl2ConjAut_apply, ← map_inv (GeneralLinearGroup.scalar (Fin 2)) u,
    GeneralLinearGroup.coe_scalar, GeneralLinearGroup.coe_scalar]
  simp only [scalar_apply, mul_diagonal, diagonal_mul, MonoidHom.one_apply, AlgEquiv.one_apply]
  rw [mul_right_comm, Units.mul_inv, one_mul]

/-- The conjugation homomorphism
$\mathrm{PGL}_2(\mathbb{C}) \to \mathrm{Aut}_{\mathbb{C}}(M_2(\mathbb{C}))$ sending the projective
class of $B \in \mathrm{GL}_2(\mathbb{C})$ to $X \mapsto B X B^{-1}$. -/
noncomputable def pglConjHom :
    PGL(2, ℂ) →* (Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :=
  ProjGenLinGroup.lift gl2ConjAut gl2ConjAut_comp_scalar

/-- Defining formula for `pglConjHom`. -/
theorem pglConjHom_def :
    pglConjHom = ProjGenLinGroup.lift gl2ConjAut gl2ConjAut_comp_scalar := rfl

/-- The $\mathbb{C}$-algebra automorphism of $M_2(\mathbb{C})$ induced by
$g \in \mathrm{PGL}_2(\mathbb{C})$. -/
noncomputable abbrev pglConjAut (g : PGL(2, ℂ)) :
    Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  pglConjHom g

@[simp, grind =]
theorem pglConjHom_mk_apply (B : GL (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pglConjHom (ProjGenLinGroup.mk B) X =
      (B : Matrix (Fin 2) (Fin 2) ℂ) * X * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pglConjHom_def, ProjGenLinGroup.lift_mk, gl2ConjAut_apply]

/-- **Skolem–Noether for $M_2(\mathbb{C})$**: the conjugation homomorphism
$\mathrm{PGL}_2(\mathbb{C}) \to \mathrm{Aut}_{\mathbb{C}}(M_2(\mathbb{C}))$ is bijective. -/
theorem pglConjHom_bijective : Function.Bijective pglConjHom := by
  constructor
  · intro g₁ g₂ h
    induction g₁ using ProjGenLinGroup.induction_on with | mk B₁ =>
    induction g₂ using ProjGenLinGroup.induction_on with | mk B₂ =>
    have h1 : ∀ C : GL (Fin 2) ℂ,
        pglConjHom (ProjGenLinGroup.mk (B₁ * B₂⁻¹)) (C : Matrix (Fin 2) (Fin 2) ℂ) = C := fun C ↦ by
      rw [map_mul, map_inv, map_mul, map_inv, h, mul_inv_cancel, AlgEquiv.one_apply]
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ProjGenLinGroup.mk_eq_one, Subgroup.mem_center_iff]
    intro C
    have hC := h1 C
    rw [pglConjHom_mk_apply, Units.mul_inv_eq_iff_eq_mul] at hC
    exact Units.ext hC.symm
  · intro σ
    obtain ⟨B, hB⟩ := TauCeti.exists_unit_conj_of_algEquiv ℂ σ
    exact ⟨ProjGenLinGroup.mk B, AlgEquiv.ext fun X ↦ by rw [pglConjHom_mk_apply, hB X]⟩

/-- The group isomorphism
$\mathrm{PGL}_2(\mathbb{C}) \simeq \mathrm{Aut}_{\mathbb{C}}(M_2(\mathbb{C}))$ given by
conjugation. -/
noncomputable def pglEquivAut :
    PGL(2, ℂ) ≃* (Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :=
  MulEquiv.ofBijective pglConjHom pglConjHom_bijective

/-- Defining formula for `pglEquivAut`. -/
theorem pglEquivAut_def :
    pglEquivAut = MulEquiv.ofBijective pglConjHom pglConjHom_bijective := rfl

@[simp, grind =]
theorem pglEquivAut_apply (g : PGL(2, ℂ)) : pglEquivAut g = pglConjHom g := rfl

/-- Every conjugation automorphism in $\mathrm{PGL}_2(\mathbb{C})$ preserves the traceless
matrices $\mathfrak{sl}_2(\mathbb{C})$. -/
theorem mem_sl2_pglConjHom (g : PGL(2, ℂ)) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    pglConjHom g X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := by
  induction g using ProjGenLinGroup.induction_on with | mk B =>
  rw [LieAlgebra.SpecialLinear.mem_sl_iff] at hX ⊢
  rw [pglConjHom_mk_apply, Matrix.trace_mul_cycle, B.inv_mul, Matrix.one_mul, hX]

/-- Every conjugation automorphism in $\mathrm{PGL}_2(\mathbb{C})$ maps
$\mathfrak{sl}_2(\mathbb{C})$ onto itself as a Lie subalgebra. -/
theorem map_sl2_pglConjHom (g : PGL(2, ℂ)) :
    (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).map (pglConjHom g).toLieEquiv.toLieHom =
      LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := by
  ext X
  simp only [LieSubalgebra.mem_map, AlgEquiv.toLieEquiv_apply, LieEquiv.coe_toLieHom]
  refine ⟨fun ⟨Y, hY, hYX⟩ ↦ hYX ▸ mem_sl2_pglConjHom g hY,
    fun hX ↦ ⟨(pglConjHom g⁻¹) X, mem_sl2_pglConjHom g⁻¹ hX, ?_⟩⟩
  rw [map_inv]; exact (pglConjHom g).apply_symm_apply X

/-- The Lie algebra automorphism of $\mathfrak{sl}_2(\mathbb{C})$ induced by
$g \in \mathrm{PGL}_2(\mathbb{C})$ via conjugation. -/
noncomputable def pglAdjointLieEquiv (g : PGL(2, ℂ)) :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  LieEquiv.ofSubalgebras _ _ (pglConjHom g).toLieEquiv (map_sl2_pglConjHom g)

/-- Defining formula for `pglAdjointLieEquiv`. -/
theorem pglAdjointLieEquiv_def (g : PGL(2, ℂ)) :
    pglAdjointLieEquiv g =
      LieEquiv.ofSubalgebras _ _ (pglConjHom g).toLieEquiv (map_sl2_pglConjHom g) := rfl

@[simp, grind =]
theorem coe_pglAdjointLieEquiv_apply (g : PGL(2, ℂ))
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    (pglAdjointLieEquiv g X : Matrix (Fin 2) (Fin 2) ℂ) = pglConjHom g X.1 := rfl

/-- The group homomorphism
$\mathrm{PGL}_2(\mathbb{C}) \to \mathrm{GL}_{\mathbb{C}}(\mathfrak{sl}_2(\mathbb{C}))$ given by the
adjoint conjugation action on $\mathfrak{sl}_2(\mathbb{C})$. -/
noncomputable def pglAdjointHom :
    PGL(2, ℂ) →*
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) where
  toFun g := (pglAdjointLieEquiv g).toLinearEquiv
  map_one' := by ext1 X; ext1; simp [pglAdjointLieEquiv]
  map_mul' g₁ g₂ := by ext1 X; ext1; simp [pglAdjointLieEquiv]

/-- Defining formula for `pglAdjointHom`. -/
theorem pglAdjointHom_def (g : PGL(2, ℂ)) :
    pglAdjointHom g = (pglAdjointLieEquiv g).toLinearEquiv := rfl

@[simp, grind =]
theorem coe_pglAdjointHom_apply (g : PGL(2, ℂ))
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    (pglAdjointHom g X : Matrix (Fin 2) (Fin 2) ℂ) = pglConjHom g X.1 := rfl

/-- If a $2 \times 2$ complex matrix commutes with every traceless matrix, it is scalar; hence
the adjoint representation
$\mathrm{PGL}_2(\mathbb{C}) \to \mathrm{GL}_{\mathbb{C}}(\mathfrak{sl}_2(\mathbb{C}))$ is injective
(faithful). -/
theorem pglAdjointHom_injective : Function.Injective pglAdjointHom := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  induction g using ProjGenLinGroup.induction_on with | mk B =>
  rw [MonoidHom.mem_ker] at hg
  have hcomm : Pairwise fun i j : Fin 2 ↦
      Commute (Matrix.single i j (1 : ℂ)) (B : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro i j hij
    have hmem : Matrix.single i j (1 : ℂ) ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
      LieAlgebra.SpecialLinear.mem_sl_iff.mpr (Matrix.trace_single_eq_of_ne i j 1 hij)
    have hfix : pglConjHom (ProjGenLinGroup.mk B) (Matrix.single i j 1) = Matrix.single i j 1 := by
      simpa using congrArg Subtype.val (LinearEquiv.congr_fun hg ⟨Matrix.single i j 1, hmem⟩)
    rw [pglConjHom_mk_apply, Units.mul_inv_eq_iff_eq_mul] at hfix
    exact hfix.symm
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  exact Matrix.mem_range_scalar_of_commute_single hcomm

end PGL2Conjugation

section Sl2StdBasis

open LieAlgebra.SpecialLinear (sl mem_sl_iff)

/-- Standard basis coordinates on $\mathfrak{sl}_2(\mathbb{C})$ sending
$\begin{pmatrix} a & b \\ c & -a \end{pmatrix}$ to $(a, b, c) \in \mathbb{C}^3$. -/
noncomputable def sl2CoordEquiv : sl (Fin 2) ℂ ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun X := ![X.1 0 0, X.1 0 1, X.1 1 0]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun v := ⟨Matrix.of ![![v 0, v 1], ![v 2, -v 0]],
    mem_sl_iff.mpr (by simp [Matrix.trace, Fin.sum_univ_two])⟩
  left_inv X := by
    apply Subtype.ext; ext i j
    have htr : X.1 0 0 + X.1 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using mem_sl_iff.mp X.2
    fin_cases i <;> fin_cases j <;>
      simp [show -X.1 0 0 = X.1 1 1 from (eq_neg_of_add_eq_zero_right htr).symm]
  right_inv v := by ext i; fin_cases i <;> simp

@[simp, grind =]
theorem sl2CoordEquiv_apply (X : sl (Fin 2) ℂ) :
    sl2CoordEquiv X = ![X.1 0 0, X.1 0 1, X.1 1 0] := rfl

@[simp, grind =]
theorem coe_sl2CoordEquiv_symm_apply (v : Fin 3 → ℂ) :
    (sl2CoordEquiv.symm v : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![v 0, v 1], ![v 2, -v 0]] := rfl

/-- The standard basis $(v_1, v_2, v_3) = (e_{11} - e_{22}, e_{12}, e_{21})$ of
$\mathfrak{sl}_2(\mathbb{C})$. -/
noncomputable def sl2StdBasis : Module.Basis (Fin 3) ℂ (sl (Fin 2) ℂ) :=
  Module.Basis.ofRepr (sl2CoordEquiv.trans (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3)).symm)

/-- Defining formula for `sl2StdBasis`. -/
theorem sl2StdBasis_def :
    sl2StdBasis =
      Module.Basis.ofRepr (sl2CoordEquiv.trans (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3)).symm) :=
  rfl

@[simp, grind =]
theorem coe_sl2StdBasis_zero :
    (sl2StdBasis 0 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![1, 0], ![0, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2StdBasis]

@[simp, grind =]
theorem coe_sl2StdBasis_one :
    (sl2StdBasis 1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![0, 1], ![0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2StdBasis]

@[simp, grind =]
theorem coe_sl2StdBasis_two :
    (sl2StdBasis 2 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![0, 0], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2StdBasis]

@[simp, grind =]
theorem sl2StdBasis_repr_apply (X : sl (Fin 2) ℂ) :
    (sl2StdBasis.repr X : Fin 3 → ℂ) = ![X.1 0 0, X.1 0 1, X.1 1 0] := by
  ext i; fin_cases i <;> simp [sl2StdBasis]

/-- Explicit expansion of a traceless $2 \times 2$ complex matrix in the standard basis
$(e_{11} - e_{22}, e_{12}, e_{21})$ of $\mathfrak{sl}_2(\mathbb{C})$. -/
theorem sl2StdBasis_repr (a b c : ℂ) :
    ((a • sl2StdBasis 0 + b • sl2StdBasis 1 + c • sl2StdBasis 2 : sl (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![a, b], ![c, -a]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end Sl2StdBasis

/-! ### 2. Elementary $2 \times 2$ Complex Matrix Helpers -/

section Matrix2Helpers

private lemma exists_root_complex {n : ℕ} (hn : 0 < n) (z : ℂ) : ∃ w : ℂ, w ^ n = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C z : Polynomial ℂ)
    (by rw [Polynomial.degree_X_pow_sub_C hn]; exact ne_of_gt (WithBot.coe_pos.mpr hn))
  exact ⟨w, sub_eq_zero.mp (by simpa using hw)⟩

/-- Every complex number has a square root. -/
theorem exists_sq_complex (z : ℂ) : ∃ w : ℂ, w ^ 2 = z :=
  exists_root_complex (by omega) z

/-- Cayley–Hamilton identity $A^2 - \mathrm{tr}(A) A + \det(A) I = 0$ for $2 \times 2$ complex
matrices. -/
theorem mat2_cayley_hamilton (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A * A - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

/-- Every singular $2 \times 2$ complex matrix has a nonzero kernel vector. -/
theorem exists_eigenvector_of_det_zero {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A.mulVec v = 0 := by
  by_cases h0 : A = 0
  · exact ⟨![1, 0], fun h ↦ by simpa using congr_fun h 0, by simp [h0]⟩
  · have htr : A * Matrix.adjugate A = 0 := by rw [Matrix.mul_adjugate, hdet, zero_smul]
    have hadj : Matrix.adjugate A ≠ 0 := fun h ↦ h0 <| by
      ext i j
      have h00 := congr_fun (congr_fun h 0) 0; have h01 := congr_fun (congr_fun h 0) 1
      have h10 := congr_fun (congr_fun h 1) 0; have h11 := congr_fun (congr_fun h 1) 1
      simp [Matrix.adjugate_fin_two] at h00 h01 h10 h11
      fin_cases i <;> fin_cases j <;> simp_all
    have hex : ∃ u : Fin 2 → ℂ, (Matrix.adjugate A).mulVec u ≠ 0 := by
      by_contra hall; push Not at hall; apply hadj
      ext i j; simpa [Matrix.mulVec_single] using congr_fun (hall (Pi.single j 1)) i
    obtain ⟨u, hu⟩ := hex
    exact ⟨(Matrix.adjugate A).mulVec u, hu, by rw [Matrix.mulVec_mulVec, htr, Matrix.zero_mulVec]⟩

private lemma vec_basis_det_ne_zero_of_eigenvectors {A : Matrix (Fin 2) (Fin 2) ℂ} {l₁ l₂ : ℂ}
    (hne : l₁ ≠ l₂) {v₁ v₂ : Fin 2 → ℂ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (he₁ : A.mulVec v₁ = l₁ • v₁) (he₂ : A.mulVec v₂ = l₂ • v₂) :
    (Matrix.of ![v₁, v₂]).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hcne, hc0⟩ :=
    exists_eigenvector_of_det_zero (by rw [Matrix.det_transpose]; exact hdet)
  have hlin : c 0 • v₁ + c 1 • v₂ = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congr_fun hc0 i
  have hA : A.mulVec (c 0 • v₁ + c 1 • v₂) = 0 := by rw [hlin, Matrix.mulVec_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, he₁, he₂] at hA
  have h1 : (l₁ - l₂) • (c 0 • v₁) = 0 := by
    have hsub : (c 0 • (l₁ • v₁) + c 1 • (l₂ • v₂)) - l₂ • (c 0 • v₁ + c 1 • v₂) = 0 := by
      rw [hA, hlin, smul_zero, sub_zero]
    rw [show (l₁ - l₂) • (c 0 • v₁) =
      (c 0 • (l₁ • v₁) + c 1 • (l₂ • v₂)) - l₂ • (c 0 • v₁ + c 1 • v₂) by ext i; simp; ring, hsub]
  have hc0z : c 0 = 0 :=
    (smul_eq_zero.mp h1).elim (fun h ↦ absurd (sub_eq_zero.mp h) hne)
      (fun h ↦ (smul_eq_zero.mp h).resolve_right hv₁)
  rw [hc0z, zero_smul, zero_add] at hlin
  have hc1z : c 1 = 0 := (smul_eq_zero.mp hlin).resolve_right hv₂
  exact hcne (by ext i; fin_cases i <;> assumption)

private lemma exists_eigenvalues_mat2 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ l₁ l₂ : ℂ, l₁ + l₂ = A.trace ∧ l₁ * l₂ = A.det := by
  obtain ⟨d, hd⟩ := exists_sq_complex (A.trace ^ 2 - 4 * A.det)
  refine ⟨(A.trace + d) / 2, (A.trace - d) / 2, by ring, ?_⟩
  rw [show ((A.trace + d) / 2) * ((A.trace - d) / 2) = (A.trace ^ 2 - d ^ 2) / 4 by ring, hd]
  ring

private lemma det_sub_scalar_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ} {l₁ l₂ : ℂ}
    (htr : l₁ + l₂ = A.trace) (hdet : l₁ * l₂ = A.det) :
    (A - l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
  rw [show (A - l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = A.det - l₁ * A.trace + l₁ ^ 2 by
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]; ring, ← htr, ← hdet]
  ring

/-- Every $2 \times 2$ complex matrix with distinct eigenvalues $l_1 \ne l_2$ is diagonalizable
in $\mathrm{GL}_2(\mathbb{C})$. -/
theorem diagonalize_of_distinct_eigenvalues {A : Matrix (Fin 2) (Fin 2) ℂ} {l₁ l₂ : ℂ}
    (htr : l₁ + l₂ = A.trace) (hdet : l₁ * l₂ = A.det) (hne : l₁ ≠ l₂) :
    ∃ B : GL (Fin 2) ℂ,
      (B : Matrix (Fin 2) (Fin 2) ℂ) * A * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![l₁, l₂] := by
  obtain ⟨v₁, hv₁, hker₁⟩ := exists_eigenvector_of_det_zero (det_sub_scalar_eq_zero htr hdet)
  obtain ⟨v₂, hv₂, hker₂⟩ := exists_eigenvector_of_det_zero
    (det_sub_scalar_eq_zero (by rw [add_comm, htr]) (by rw [mul_comm, hdet]))
  have he₁ : A.mulVec v₁ = l₁ • v₁ :=
    sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hker₁)
  have he₂ : A.mulVec v₂ = l₂ • v₂ :=
    sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hker₂)
  let P : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![v₁, v₂]).transpose
    (by rw [Matrix.det_transpose]; exact vec_basis_det_ne_zero_of_eigenvectors hne hv₁ hv₂ he₁ he₂)
  have hAP : A * (P : Matrix (Fin 2) (Fin 2) ℂ) =
      (P : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![l₁, l₂] := by
    ext i j; fin_cases j
    · simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
        congr_fun he₁ i
    · simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
        congr_fun he₂ i
  exact ⟨P⁻¹, by rw [inv_inv, Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, P.inv_mul, Matrix.one_mul]⟩

private lemma exists_conj_diagonal_of_pow_eq_one {n : ℕ} (hn : 0 < n) (A : GL (Fin 2) ℂ)
    (hAn : A ^ n = 1) :
    ∃ (B : GL (Fin 2) ℂ) (α β : ℂ), α ^ n = 1 ∧ β ^ n = 1 ∧
      (B : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) *
        (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![α, β] := by
  obtain ⟨l₁, l₂, htr, hdet⟩ := exists_eigenvalues_mat2 (A : Matrix (Fin 2) (Fin 2) ℂ)
  by_cases hne : l₁ ≠ l₂
  · obtain ⟨B, hB⟩ := diagonalize_of_distinct_eigenvalues htr hdet hne
    have hpow : Matrix.diagonal ![l₁, l₂] ^ n = 1 := by
      have hconj : (B * A * B⁻¹) ^ n = (1 : GL (Fin 2) ℂ) := by
        rw [conj_pow, hAn, mul_one, mul_inv_cancel]
      have hval : ((B * A * B⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ^ n = 1 := by
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hconj
      rwa [Units.val_mul, Units.val_mul, hB] at hval
    rw [Matrix.diagonal_pow] at hpow
    exact ⟨B, l₁, l₂, by simpa using congr_fun (congr_fun hpow 0) 0,
      by simpa using congr_fun (congr_fun hpow 1) 1, hB⟩
  · push Not at hne; subst hne
    have hbinom_nilp : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ), M * M = 0 →
        ∀ k : ℕ, (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + M) ^ (k + 1) =
          (l₁ ^ (k + 1)) • 1 + ((k + 1 : ℕ) : ℂ) • (l₁ ^ k) • M := by
      intro M hMsq k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, add_mul, mul_add, mul_add]
        have hM2 : ((↑(k + 1) : ℂ) • l₁ ^ k • M) * M = 0 := by
          rw [smul_mul_assoc, smul_mul_assoc, hMsq, smul_zero, smul_zero]
        rw [hM2, add_zero, smul_mul_smul_comm, Matrix.one_mul, smul_mul_assoc, Matrix.one_mul,
          mul_smul_comm, Matrix.mul_one]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pow_succ, smul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        split_ifs <;> ring
    let N : Matrix (Fin 2) (Fin 2) ℂ := (A : Matrix (Fin 2) (Fin 2) ℂ) - l₁ • 1
    have hNsq : N * N = 0 := by
      have hch := mat2_cayley_hamilton (A : Matrix (Fin 2) (Fin 2) ℂ)
      rw [← htr, ← hdet] at hch
      exact (show N * N = _ by
        ext i j; simp [N, Matrix.mul_sub, Matrix.sub_mul, add_smul]; ring).trans hch
    have hAeq : (A : Matrix (Fin 2) (Fin 2) ℂ) = l₁ • 1 + N := by simp [N]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hAn_val :
        (l₁ ^ (m + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((m + 1 : ℕ) : ℂ) • (l₁ ^ m) • N = 1 := by
      rw [← hbinom_nilp N hNsq m, ← hAeq]
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hAn
    have hl₁_ne : l₁ ≠ 0 := fun hz ↦ A.det.ne_zero <| by
      change (A : Matrix (Fin 2) (Fin 2) ℂ).det = 0
      rw [← hdet, hz, zero_mul]
    have htrN : N.trace = 0 := by simp [N, Matrix.trace_sub, ← htr]; ring
    have hl₁n : l₁ ^ (m + 1) = 1 := by
      have htr_eq := congrArg Matrix.trace hAn_val
      simp only [Matrix.trace_add, Matrix.trace_smul, htrN, smul_zero, add_zero,
        Matrix.trace_one, Fintype.card_fin] at htr_eq
      exact mul_right_cancel₀ two_ne_zero (by simpa [smul_eq_mul] using htr_eq)
    have hN0 : N = 0 := by
      rw [hl₁n, one_smul, add_eq_left, smul_smul] at hAn_val
      exact (smul_eq_zero.mp hAn_val).resolve_left
        (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) (pow_ne_zero _ hl₁_ne))
    rw [hN0, add_zero] at hAeq
    refine ⟨1, l₁, l₁, hl₁n, hl₁n, ?_⟩
    rw [Units.val_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, hAeq]
    ext i j; fin_cases i <;> fin_cases j <;> simp

end Matrix2Helpers

/-! ### 3. Cyclic Groups $\mathbb{Z}_n$ ($n \ge 2$) -/

section CyclicAction

/-- The diagonal invertible matrix $\mathrm{diag}(1, \omega) \in \mathrm{GL}_2(\mathbb{C})$ for a
nonzero scalar $\omega \in \mathbb{C}$. -/
noncomputable def cyclicGenMatrix (ω : ℂ) (hω : ω ≠ 0) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![1, ω]) (by simp [hω])

/-- Defining formula for the underlying matrix of `cyclicGenMatrix`. -/
@[simp, grind =]
theorem coe_cyclicGenMatrix (ω : ℂ) (hω : ω ≠ 0) :
    (cyclicGenMatrix ω hω : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![1, ω] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cyclicGenMatrix]

@[grind =]
theorem coe_cyclicGenMatrix_inv (ω : ℂ) (hω : ω ≠ 0) :
    (↑(cyclicGenMatrix ω hω)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![1, ω⁻¹] := by
  have hmul :
      (cyclicGenMatrix ω hω : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![1, ω⁻¹] = 1 := by
    rw [coe_cyclicGenMatrix, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ hω]
  calc (↑(cyclicGenMatrix ω hω)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)
      = (↑(cyclicGenMatrix ω hω)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *
          ((cyclicGenMatrix ω hω : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![1, ω⁻¹]) := by
            rw [hmul, Matrix.mul_one]
    _ = ((↑(cyclicGenMatrix ω hω)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *
          (cyclicGenMatrix ω hω : Matrix (Fin 2) (Fin 2) ℂ)) * Matrix.diagonal ![1, ω⁻¹] := by
            rw [Matrix.mul_assoc]
    _ = Matrix.diagonal ![1, ω⁻¹] := by rw [(cyclicGenMatrix ω hω).inv_mul, Matrix.one_mul]

/-- Powers of `cyclicGenMatrix` act diagonally as $\mathrm{diag}(1, \omega^k)$. -/
theorem cyclicGenMatrix_pow (ω : ℂ) (hω : ω ≠ 0) (k : ℕ) :
    ((cyclicGenMatrix ω hω ^ k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![1, ω ^ k] := by
  rw [Units.val_pow_eq_pow_val, coe_cyclicGenMatrix, Matrix.diagonal_pow]; simp

private lemma pgl_cyclicGenMatrix_pow_n {n : ℕ} [NeZero n] {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    ProjGenLinGroup.mk (cyclicGenMatrix ω (hω.ne_zero NeZero.out)) ^ n = 1 := by
  rw [← map_pow]
  have h1 : cyclicGenMatrix ω (hω.ne_zero NeZero.out) ^ n = 1 := by
    apply Units.ext; rw [cyclicGenMatrix_pow, hω.pow_eq_one, Units.val_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h1, map_one]

/-- The canonical faithful action $\mathbb{Z}_n \to \mathrm{PGL}_2(\mathbb{C})$ sending the
generator $1 \in \mathbb{Z}_n$ to the projective class of $\mathrm{diag}(1, \omega)$ for a
primitive $n$-th root of unity $\omega$. -/
noncomputable def cyclicPGLAction (n : ℕ) [NeZero n] (ω : ℂ) (hω : IsPrimitiveRoot ω n) :
    Multiplicative (ZMod n) →* PGL(2, ℂ) :=
  (ZMod.lift n ⟨zmultiplesHom (Additive PGL(2, ℂ))
      (Additive.ofMul (ProjGenLinGroup.mk (cyclicGenMatrix ω (hω.ne_zero NeZero.out)))), by
    simpa using congrArg Additive.ofMul (pgl_cyclicGenMatrix_pow_n hω)⟩).toMultiplicativeLeft

/-- Defining formula for `cyclicPGLAction`. -/
theorem cyclicPGLAction_def (n : ℕ) [NeZero n] (ω : ℂ) (hω : IsPrimitiveRoot ω n) :
    cyclicPGLAction n ω hω =
      (ZMod.lift n ⟨zmultiplesHom (Additive PGL(2, ℂ))
        (Additive.ofMul (ProjGenLinGroup.mk (cyclicGenMatrix ω (hω.ne_zero NeZero.out)))), by
      simpa using congrArg Additive.ofMul (pgl_cyclicGenMatrix_pow_n hω)⟩).toMultiplicativeLeft :=
  rfl

@[simp, grind =]
theorem cyclicPGLAction_ofAdd_natCast (n : ℕ) [NeZero n] (ω : ℂ) (hω : IsPrimitiveRoot ω n)
    (k : ℕ) :
    cyclicPGLAction n ω hω (Multiplicative.ofAdd (k : ZMod n)) =
      ProjGenLinGroup.mk (cyclicGenMatrix ω (hω.ne_zero NeZero.out)) ^ k := by
  have h := ZMod.lift_coe n ⟨zmultiplesHom (Additive PGL(2, ℂ))
      (Additive.ofMul (ProjGenLinGroup.mk (cyclicGenMatrix ω (hω.ne_zero NeZero.out)))), by
    simpa using congrArg Additive.ofMul (pgl_cyclicGenMatrix_pow_n hω)⟩ (k : ℤ)
  simpa [cyclicPGLAction] using congrArg Additive.toMul h

@[simp, grind =]
theorem cyclicPGLAction_ofAdd_one (n : ℕ) [NeZero n] (ω : ℂ) (hω : IsPrimitiveRoot ω n) :
    cyclicPGLAction n ω hω (Multiplicative.ofAdd (1 : ZMod n)) =
      ProjGenLinGroup.mk (cyclicGenMatrix ω (hω.ne_zero NeZero.out)) := by
  simpa using cyclicPGLAction_ofAdd_natCast n ω hω 1

/-- Explicit conjugation formula for the generator of $\mathbb{Z}_n$ on
$\mathfrak{sl}_2(\mathbb{C})$:
$g \cdot \begin{pmatrix} a & b \\ c & -a \end{pmatrix} =
\begin{pmatrix} a & \omega^{-1} b \\ \omega c & -a \end{pmatrix}$. -/
theorem pglConjHom_cyclicPGLAction_ofAdd_one (n : ℕ) [NeZero n] (ω : ℂ)
    (hω : IsPrimitiveRoot ω n) (a b c : ℂ) :
    pglConjHom (cyclicPGLAction n ω hω (Multiplicative.ofAdd (1 : ZMod n)))
      (Matrix.of ![![a, b], ![c, -a]]) =
      Matrix.of ![![a, ω⁻¹ * b], ![ω * c, -a]] := by
  have hω_ne : ω ≠ 0 := hω.ne_zero NeZero.out
  rw [cyclicPGLAction_ofAdd_one, pglConjHom_mk_apply, coe_cyclicGenMatrix, coe_cyclicGenMatrix_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · field_simp [hω_ne]

/-- The canonical cyclic action $\mathbb{Z}_n \to \mathrm{PGL}_2(\mathbb{C})$ is injective
(faithful). -/
theorem cyclicPGLAction_injective (n : ℕ) [NeZero n] (ω : ℂ) (hω : IsPrimitiveRoot ω n) :
    Function.Injective (cyclicPGLAction n ω hω) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  let k : ℕ := (Multiplicative.toAdd x).val
  have hxk : x = Multiplicative.ofAdd (k : ZMod n) := by simp [k]
  rw [hxk, cyclicPGLAction_ofAdd_natCast, ← map_pow, ProjGenLinGroup.mk_eq_one,
    GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hx
  obtain ⟨s, hs⟩ := hx
  rw [cyclicGenMatrix_pow] at hs
  have hs0 : s = 1 := by simpa using congr_fun (congr_fun hs 0) 0
  have hs1 : ω ^ k = 1 := by
    have h11 := congr_fun (congr_fun hs 1) 1
    rw [hs0] at h11; simpa using h11.symm
  have hk0 : k = 0 :=
    Nat.eq_zero_of_dvd_of_lt ((hω.pow_eq_one_iff_dvd k).mp hs1) (Multiplicative.toAdd x).val_lt
  rw [hxk, hk0, Nat.cast_zero, ofAdd_zero]

/-- **Conjugacy normal form for faithful cyclic actions**: every injective homomorphism
$\varphi : \mathbb{Z}_n \to \mathrm{PGL}_2(\mathbb{C})$ ($n \ge 2$) is conjugate in
$\mathrm{PGL}_2(\mathbb{C})$ to `cyclicPGLAction n ω hω` for some primitive $n$-th root of
unity $\omega \in \mathbb{C}$. -/
theorem exists_conj_eq_cyclicPGLAction {n : ℕ} (hn : 2 ≤ n)
    {φ : Multiplicative (ZMod n) →* PGL(2, ℂ)} (hφ : Function.Injective φ) :
    have : NeZero n := ⟨by omega⟩
    ∃ (B : GL (Fin 2) ℂ) (ω : ℂ) (hω : IsPrimitiveRoot ω n),
      ∀ g : Multiplicative (ZMod n),
        ProjGenLinGroup.mk B * φ g * (ProjGenLinGroup.mk B)⁻¹ =
          cyclicPGLAction n ω hω g := by
  have hnz : NeZero n := ⟨by omega⟩
  let g₁ : Multiplicative (ZMod n) := Multiplicative.ofAdd (1 : ZMod n)
  obtain ⟨A₀, hA₀⟩ := ProjGenLinGroup.mk_surjective (φ g₁)
  have hmk_pow : ProjGenLinGroup.mk (A₀ ^ n) = 1 := by
    rw [map_pow, hA₀, ← map_pow]
    have hg₁_pow : g₁ ^ n = 1 := by
      change Multiplicative.ofAdd ((n : ℕ) • (1 : ZMod n)) = 1; simp
    rw [hg₁_pow, map_one]
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar] at hmk_pow
  obtain ⟨s, hs⟩ := hmk_pow
  obtain ⟨r, hr⟩ := exists_root_complex (by omega : 0 < n) (s : ℂ)⁻¹
  have hr_ne : r ≠ 0 := fun h0 ↦
    inv_ne_zero s.ne_zero (by rw [h0, zero_pow (by omega)] at hr; exact hr.symm)
  let rU : ℂˣ := Units.mk0 r hr_ne
  let A : GL (Fin 2) ℂ := A₀ * GeneralLinearGroup.scalar (Fin 2) rU
  have hA_mk : ProjGenLinGroup.mk A = φ g₁ := by
    rw [map_mul, ProjGenLinGroup.mk_scalar, mul_one, hA₀]
  have hAn : A ^ n = 1 := by
    have hcomm : Commute A₀ (GeneralLinearGroup.scalar (Fin 2) rU) :=
      (GeneralLinearGroup.scalar_commute rU A₀).symm
    rw [hcomm.mul_pow, ← hs, ← map_pow,
      show rU ^ n = s⁻¹ by ext; simp [rU, hr], ← map_mul, mul_inv_cancel, map_one]
  obtain ⟨B, α, β, hαn, hβn, hB⟩ := exists_conj_diagonal_of_pow_eq_one (by omega) A hAn
  have hα_ne : α ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, zero_pow (by omega)] at hαn; exact hαn)
  have hβ_ne : β ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, zero_pow (by omega)] at hβn; exact hβn)
  let ω : ℂ := α⁻¹ * β
  have hω_ne : ω ≠ 0 := mul_ne_zero (inv_ne_zero hα_ne) hβ_ne
  have hconj_gen :
      ProjGenLinGroup.mk B * φ g₁ * (ProjGenLinGroup.mk B)⁻¹ =
        ProjGenLinGroup.mk (cyclicGenMatrix ω hω_ne) := by
    rw [← hA_mk, ← map_inv, ← map_mul, ← map_mul, ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨Units.mk0 α⁻¹ (inv_ne_zero hα_ne), Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hB, GeneralLinearGroup.coe_scalar,
      coe_cyclicGenMatrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ω, mul_inv_cancel₀ hα_ne, mul_comm]
  have hω : IsPrimitiveRoot ω n := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by simp [ω, mul_pow, inv_pow, hαn, hβn], fun l hl ↦ ?_⟩
    have hpow1 : ProjGenLinGroup.mk (cyclicGenMatrix ω hω_ne) ^ l = 1 := by
      rw [← map_pow, ProjGenLinGroup.mk_eq_one,
        GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
      exact ⟨1, by rw [cyclicGenMatrix_pow, hl]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    rw [← hconj_gen, conj_pow] at hpow1
    have hpow2 : φ g₁ ^ l = 1 := by
      calc φ g₁ ^ l = (ProjGenLinGroup.mk B)⁻¹ *
              (ProjGenLinGroup.mk B * φ g₁ ^ l * (ProjGenLinGroup.mk B)⁻¹) *
              ProjGenLinGroup.mk B := by group
        _ = (ProjGenLinGroup.mk B)⁻¹ * 1 * ProjGenLinGroup.mk B := by rw [hpow1]
        _ = 1 := by group
    have hg₁_l : g₁ ^ l = 1 := hφ (by rw [map_pow, hpow2, map_one])
    exact (ZMod.natCast_eq_zero_iff l n).mp
      (by simpa [g₁] using congrArg Multiplicative.toAdd hg₁_l)
  refine ⟨B, ω, hω, fun g ↦ ?_⟩
  let k : ℕ := (Multiplicative.toAdd g).val
  have hgk : g = g₁ ^ k := by
    have h1 : g = Multiplicative.ofAdd (k : ZMod n) := by simp [k]
    rw [h1]
    change Multiplicative.ofAdd (k : ZMod n) = Multiplicative.ofAdd (k • (1 : ZMod n)); simp
  rw [hgk, map_pow, ← conj_pow, hconj_gen, map_pow, cyclicPGLAction_ofAdd_one]

end CyclicAction

/-! ### 4. Dihedral Groups $D_n$ ($n \ge 3$) -/

section DihedralAction

/-- The reflection matrix $h = e_{12} + e_{21} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{C})$. -/
noncomputable def dihedralReflMatrix : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(0 : ℂ), 1], ![1, 0]])
    (by norm_num [det_fin_two])

/-- Defining formula for the underlying matrix of `dihedralReflMatrix`. -/
@[simp, grind =]
theorem coe_dihedralReflMatrix :
    (dihedralReflMatrix : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![0, 1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dihedralReflMatrix]

@[simp, grind =]
theorem dihedralReflMatrix_sq : dihedralReflMatrix * dihedralReflMatrix = 1 := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem dihedralReflMatrix_inv : dihedralReflMatrix⁻¹ = dihedralReflMatrix :=
  inv_eq_of_mul_eq_one_right dihedralReflMatrix_sq

/-- Auxiliary reflection product in $\mathrm{PGL}_2(\mathbb{C})$ satisfying the involutive
relation for `TauCeti.dihedralHom`. -/
theorem pgl_dihedral_refl_sq :
    ProjGenLinGroup.mk dihedralReflMatrix * ProjGenLinGroup.mk dihedralReflMatrix = 1 := by
  rw [← map_mul, dihedralReflMatrix_sq, map_one]

/-- Auxiliary second reflection involution in $\mathrm{PGL}_2(\mathbb{C})$. -/
theorem pgl_dihedral_second_refl_sq {ω : ℂ} (hω : ω ≠ 0) :
    (ProjGenLinGroup.mk dihedralReflMatrix *
      ProjGenLinGroup.mk (cyclicGenMatrix ω hω)) *
    (ProjGenLinGroup.mk dihedralReflMatrix *
      ProjGenLinGroup.mk (cyclicGenMatrix ω hω)) = 1 := by
  have hmul : (ProjGenLinGroup.mk dihedralReflMatrix *
      ProjGenLinGroup.mk (cyclicGenMatrix ω hω)) *
    (ProjGenLinGroup.mk dihedralReflMatrix *
      ProjGenLinGroup.mk (cyclicGenMatrix ω hω)) =
    ProjGenLinGroup.mk ((dihedralReflMatrix * cyclicGenMatrix ω hω) *
      (dihedralReflMatrix * cyclicGenMatrix ω hω)) := by simp [map_mul]
  rw [hmul, ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  refine ⟨ω, ?_⟩
  rw [Units.val_mul, Units.val_mul, coe_dihedralReflMatrix, coe_cyclicGenMatrix]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Auxiliary product order relation in $\mathrm{PGL}_2(\mathbb{C})$ for `TauCeti.dihedralHom`. -/
theorem pgl_dihedral_prod_pow {n : ℕ} [NeZero n] {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    (ProjGenLinGroup.mk dihedralReflMatrix *
      (ProjGenLinGroup.mk dihedralReflMatrix *
        ProjGenLinGroup.mk (cyclicGenMatrix ω (hω.ne_zero NeZero.out)))) ^ n = 1 := by
  rw [← mul_assoc, pgl_dihedral_refl_sq, one_mul]
  exact pgl_cyclicGenMatrix_pow_n hω

/-- The canonical faithful action $D_n \to \mathrm{PGL}_2(\mathbb{C})$ sending the rotation
generator $r_1$ to $\mathrm{diag}(1, \omega)$ and the reflection $sr_0$ to
$\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
noncomputable def dihedralPGLAction (n : ℕ) [NeZero n] (ω : ℂ) (hω : IsPrimitiveRoot ω n) :
    DihedralGroup n →* PGL(2, ℂ) :=
  TauCeti.dihedralHom pgl_dihedral_refl_sq
    (pgl_dihedral_second_refl_sq (hω.ne_zero NeZero.out))
    (pgl_dihedral_prod_pow hω)

/-- Defining formula for `dihedralPGLAction`. -/
theorem dihedralPGLAction_def (n : ℕ) [NeZero n] (ω : ℂ) (hω : IsPrimitiveRoot ω n) :
    dihedralPGLAction n ω hω =
      TauCeti.dihedralHom pgl_dihedral_refl_sq
        (pgl_dihedral_second_refl_sq (hω.ne_zero NeZero.out))
        (pgl_dihedral_prod_pow hω) := rfl

@[simp, grind =]
theorem dihedralPGLAction_r_natCast (n : ℕ) [NeZero n] (ω : ℂ) (hω : IsPrimitiveRoot ω n)
    (k : ℕ) :
    dihedralPGLAction n ω hω (.r (k : ZMod n)) =
      ProjGenLinGroup.mk (cyclicGenMatrix ω (hω.ne_zero NeZero.out)) ^ k := by
  rw [dihedralPGLAction_def, TauCeti.dihedralHom_r, ← mul_assoc, pgl_dihedral_refl_sq, one_mul]
  let g0 := ProjGenLinGroup.mk (cyclicGenMatrix ω (hω.ne_zero NeZero.out))
  have hmod : (ZMod.cast (k : ZMod n) : ℤ) ≡ (k : ℤ) [ZMOD (n : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast, Int.cast_natCast]
  have hdvd : (orderOf g0 : ℤ) ∣ (n : ℤ) :=
    Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one (pgl_cyclicGenMatrix_pow_n hω))
  rw [zpow_eq_zpow_iff_modEq.mpr (hmod.of_dvd hdvd), zpow_natCast]

@[simp, grind =]
theorem dihedralPGLAction_r_one (n : ℕ) [NeZero n] (ω : ℂ) (hω : IsPrimitiveRoot ω n) :
    dihedralPGLAction n ω hω (.r 1) =
      ProjGenLinGroup.mk (cyclicGenMatrix ω (hω.ne_zero NeZero.out)) := by
  simpa using dihedralPGLAction_r_natCast n ω hω 1

@[simp, grind =]
theorem dihedralPGLAction_sr_zero (n : ℕ) [NeZero n] (ω : ℂ) (hω : IsPrimitiveRoot ω n) :
    dihedralPGLAction n ω hω (.sr 0) = ProjGenLinGroup.mk dihedralReflMatrix := by
  rw [dihedralPGLAction_def, TauCeti.dihedralHom_sr, ZMod.cast_zero, zpow_zero, mul_one]

/-- Explicit conjugation formula for the rotation generator $r_1 \in D_n$ on
$\mathfrak{sl}_2(\mathbb{C})$:
$g \cdot \begin{pmatrix} a & b \\ c & -a \end{pmatrix} =
\begin{pmatrix} a & \omega^{-1} b \\ \omega c & -a \end{pmatrix}$. -/
theorem pglConjHom_dihedralPGLAction_r_one (n : ℕ) [NeZero n] (ω : ℂ)
    (hω : IsPrimitiveRoot ω n) (a b c : ℂ) :
    pglConjHom (dihedralPGLAction n ω hω (.r 1)) (Matrix.of ![![a, b], ![c, -a]]) =
      Matrix.of ![![a, ω⁻¹ * b], ![ω * c, -a]] := by
  rw [dihedralPGLAction_r_one n ω hω, ← cyclicPGLAction_ofAdd_one n ω hω]
  exact pglConjHom_cyclicPGLAction_ofAdd_one n ω hω a b c

/-- Explicit conjugation formula for the reflection generator $sr_0 \in D_n$ on
$\mathfrak{sl}_2(\mathbb{C})$:
$h \cdot \begin{pmatrix} a & b \\ c & -a \end{pmatrix} =
\begin{pmatrix} -a & c \\ b & a \end{pmatrix}$. -/
theorem pglConjHom_dihedralPGLAction_sr_zero (n : ℕ) [NeZero n] (ω : ℂ)
    (hω : IsPrimitiveRoot ω n) (a b c : ℂ) :
    pglConjHom (dihedralPGLAction n ω hω (.sr 0)) (Matrix.of ![![a, b], ![c, -a]]) =
      Matrix.of ![![-a, c], ![b, a]] := by
  rw [dihedralPGLAction_sr_zero, pglConjHom_mk_apply, dihedralReflMatrix_inv,
    coe_dihedralReflMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The canonical dihedral action $D_n \to \mathrm{PGL}_2(\mathbb{C})$ is injective (faithful). -/
theorem dihedralPGLAction_injective (n : ℕ) [NeZero n] (ω : ℂ) (hω : IsPrimitiveRoot ω n) :
    Function.Injective (dihedralPGLAction n ω hω) := by
  let s := ProjGenLinGroup.mk dihedralReflMatrix
  let g0 := ProjGenLinGroup.mk (cyclicGenMatrix ω (hω.ne_zero NeZero.out))
  let t := s * g0
  have hs1 : s ≠ 1 := fun h ↦ by
    rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at h
    obtain ⟨c, hc⟩ := h
    have h01 := congr_fun (congr_fun hc 0) 1; simp at h01
  have ht1 : t ≠ 1 := fun h ↦ by
    have hmul : ProjGenLinGroup.mk
        (dihedralReflMatrix * cyclicGenMatrix ω (hω.ne_zero NeZero.out)) = 1 := by rwa [map_mul]
    rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hmul
    obtain ⟨c, hc⟩ := hmul
    have h10 := congr_fun (congr_fun hc 1) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at h10
  have hprod : s * t = g0 := by dsimp [s, t]; rw [← mul_assoc, pgl_dihedral_refl_sq, one_mul]
  have hord : orderOf (s * t) = n := by
    rw [hprod]
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (pgl_cyclicGenMatrix_pow_n hω)) ?_
    have hpos : 0 < orderOf g0 := orderOf_pos_iff.mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos n, pgl_cyclicGenMatrix_pow_n hω⟩)
    have hpow1 : cyclicPGLAction n ω hω (Multiplicative.ofAdd (orderOf g0 : ZMod n)) =
        cyclicPGLAction n ω hω 1 := by
      rw [map_one, cyclicPGLAction_ofAdd_natCast]; exact pow_orderOf_eq_one g0
    have hz : (orderOf g0 : ZMod n) = 0 := by
      simpa using congrArg Multiplicative.toAdd (cyclicPGLAction_injective n ω hω hpow1)
    exact (ZMod.natCast_eq_zero_iff (orderOf g0) n).mp hz
  rw [dihedralPGLAction_def]
  exact TauCeti.dihedralHom_injective pgl_dihedral_refl_sq
    (pgl_dihedral_second_refl_sq (hω.ne_zero NeZero.out)) hs1 ht1 hord

private lemma antiDiag_of_conj_diag_inv {ω : ℂ} (hω : ω ≠ 0) (hω1 : ω ≠ 1) (hω2 : ω ^ 2 ≠ 1)
    (H : GL (Fin 2) ℂ)
    (hpgl : ProjGenLinGroup.mk H * ProjGenLinGroup.mk (cyclicGenMatrix ω hω) *
      (ProjGenLinGroup.mk H)⁻¹ = (ProjGenLinGroup.mk (cyclicGenMatrix ω hω))⁻¹) :
    (H : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 ∧ (H : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 ∧
      (H : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 ∧ (H : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
  rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ProjGenLinGroup.mk_eq_mk_iff] at hpgl
  obtain ⟨u, hu⟩ := hpgl
  have hmat : (H : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![1, ω] *
      Matrix.scalar (Fin 2) (u : ℂ) =
      Matrix.diagonal ![1, ω⁻¹] * (H : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmul : H * cyclicGenMatrix ω hω * GeneralLinearGroup.scalar (Fin 2) u =
        (cyclicGenMatrix ω hω)⁻¹ * H := by
      have hcomm : H⁻¹ * GeneralLinearGroup.scalar (Fin 2) u =
          GeneralLinearGroup.scalar (Fin 2) u * H⁻¹ :=
        (GeneralLinearGroup.scalar_commute u H⁻¹).symm
      calc H * cyclicGenMatrix ω hω * GeneralLinearGroup.scalar (Fin 2) u
          = H * cyclicGenMatrix ω hω * (GeneralLinearGroup.scalar (Fin 2) u * (H⁻¹ * H)) := by
              simp [mul_assoc]
        _ = H * cyclicGenMatrix ω hω * ((GeneralLinearGroup.scalar (Fin 2) u * H⁻¹) * H) := by
              simp [mul_assoc]
        _ = H * cyclicGenMatrix ω hω * H⁻¹ * GeneralLinearGroup.scalar (Fin 2) u * H := by
              rw [← hcomm]; simp [mul_assoc]
        _ = (cyclicGenMatrix ω hω)⁻¹ * H := by rw [hu]
    have hval := congrArg Units.val hmul
    simpa only [Units.val_mul, coe_cyclicGenMatrix, coe_cyclicGenMatrix_inv,
      GeneralLinearGroup.coe_scalar] using hval
  have h00 : (H : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (u : ℂ) =
      (H : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmat 0) 0
  have h01 : (H : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * ω * (u : ℂ) =
      (H : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmat 0) 1
  have h11 : (H : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * ω * (u : ℂ) =
      ω⁻¹ * (H : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmat 1) 1
  have hH00 : (H : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
    by_contra hne0
    have hu1 : (u : ℂ) = 1 := mul_left_cancel₀ hne0 (h00.trans (mul_one _).symm)
    have hH01 : (H : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      by_contra hne01; rw [hu1, mul_one] at h01
      exact hω1 (mul_left_cancel₀ hne01 (h01.trans (mul_one _).symm))
    have hH11 : (H : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
      by_contra hne11; rw [hu1, mul_one, mul_comm] at h11
      have hωeq : ω = ω⁻¹ := mul_right_cancel₀ hne11 h11
      have hsq : ω ^ 2 = 1 := by
        calc ω ^ 2 = ω * ω := sq ω
          _ = ω * ω⁻¹ := congrArg (ω * ·) hωeq
          _ = 1 := mul_inv_cancel₀ hω
      exact hω2 hsq
    exact H.det.ne_zero (by simp [Matrix.det_fin_two, hH01, hH11])
  have hH01_ne : (H : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 := fun h0 ↦
    H.det.ne_zero (by simp [Matrix.det_fin_two, hH00, h0])
  have hH10_ne : (H : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := fun h0 ↦
    H.det.ne_zero (by simp [Matrix.det_fin_two, hH00, h0])
  have hH11 : (H : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    by_contra hne11
    have huω : ω * (u : ℂ) = 1 := mul_left_cancel₀ hH01_ne (by linear_combination h01)
    rw [mul_assoc, huω, mul_one] at h11
    exact hω1 (inv_eq_one.mp (mul_right_cancel₀ hne11 (by linear_combination h11)).symm)
  exact ⟨hH00, hH11, hH01_ne, hH10_ne⟩

/-- **Conjugacy normal form for faithful dihedral actions**: every injective homomorphism
$\varphi : D_n \to \mathrm{PGL}_2(\mathbb{C})$ ($n \ge 3$) is conjugate in
$\mathrm{PGL}_2(\mathbb{C})$ to `dihedralPGLAction n ω hω` for some primitive $n$-th root
of unity $\omega \in \mathbb{C}$. -/
theorem exists_conj_eq_dihedralPGLAction {n : ℕ} (hn : 3 ≤ n)
    {φ : DihedralGroup n →* PGL(2, ℂ)} (hφ : Function.Injective φ) :
    have : NeZero n := ⟨by omega⟩
    ∃ (B : GL (Fin 2) ℂ) (ω : ℂ) (hω : IsPrimitiveRoot ω n),
      ∀ x : DihedralGroup n,
        ProjGenLinGroup.mk B * φ x * (ProjGenLinGroup.mk B)⁻¹ =
          dihedralPGLAction n ω hω x := by
  have hnz : NeZero n := ⟨by omega⟩
  have hr1_nsmul : n • Additive.ofMul (DihedralGroup.r (1 : ZMod n)) = 0 := by
    change Additive.ofMul (DihedralGroup.r (1 : ZMod n) ^ n) = Additive.ofMul 1
    rw [DihedralGroup.r_one_pow_n]
  let rotHom : Multiplicative (ZMod n) →* DihedralGroup n :=
    (ZMod.lift n ⟨zmultiplesHom (Additive (DihedralGroup n))
      (Additive.ofMul (DihedralGroup.r 1)), hr1_nsmul⟩).toMultiplicativeLeft
  have hrot_apply : ∀ k : ℕ, rotHom (Multiplicative.ofAdd (k : ZMod n)) = DihedralGroup.r k := by
    intro k
    have h := ZMod.lift_coe n ⟨zmultiplesHom (Additive (DihedralGroup n))
      (Additive.ofMul (DihedralGroup.r 1)), hr1_nsmul⟩ (k : ℤ)
    simpa [rotHom, DihedralGroup.r_one_pow k] using congrArg Additive.toMul h
  have hrot_inj : Function.Injective (φ.comp rotHom) := by
    refine hφ.comp (injective_iff_map_eq_one _ |>.mpr fun x hx ↦ ?_)
    let k := (Multiplicative.toAdd x).val
    have hxk : x = Multiplicative.ofAdd (k : ZMod n) := by simp [k]
    rw [hxk, hrot_apply] at hx
    have hk0 : (k : ZMod n) = 0 := by injection hx
    rw [hxk, hk0, ofAdd_zero]
  obtain ⟨B₁, ω, hω, hB₁⟩ := exists_conj_eq_cyclicPGLAction (by omega : 2 ≤ n) hrot_inj
  have hω_ne : ω ≠ 0 := hω.ne_zero NeZero.out
  have hB₁_r1 : ProjGenLinGroup.mk B₁ * φ (.r 1) * (ProjGenLinGroup.mk B₁)⁻¹ =
      ProjGenLinGroup.mk (cyclicGenMatrix ω hω_ne) := by
    have h1 := hB₁ (Multiplicative.ofAdd (1 : ZMod n))
    rw [MonoidHom.comp_apply, show rotHom (Multiplicative.ofAdd (1 : ZMod n)) = .r 1 by
      simpa using hrot_apply 1, cyclicPGLAction_ofAdd_one] at h1
    exact h1
  obtain ⟨H, hH⟩ := ProjGenLinGroup.mk_surjective
    (ProjGenLinGroup.mk B₁ * φ (.sr 0) * (ProjGenLinGroup.mk B₁)⁻¹)
  have hpgl_rel : ProjGenLinGroup.mk H * ProjGenLinGroup.mk (cyclicGenMatrix ω hω_ne) *
      (ProjGenLinGroup.mk H)⁻¹ = (ProjGenLinGroup.mk (cyclicGenMatrix ω hω_ne))⁻¹ := by
    rw [hH, ← hB₁_r1]
    have hdrel : (DihedralGroup.sr (0 : ZMod n)) * DihedralGroup.r 1 *
        (DihedralGroup.sr 0)⁻¹ = (DihedralGroup.r 1)⁻¹ := by simp
    have hmap := congrArg (fun z ↦ ProjGenLinGroup.mk B₁ * φ z * (ProjGenLinGroup.mk B₁)⁻¹) hdrel
    simp only [map_mul, map_inv] at hmap
    calc (ProjGenLinGroup.mk B₁ * φ (.sr 0) * (ProjGenLinGroup.mk B₁)⁻¹) *
          (ProjGenLinGroup.mk B₁ * φ (.r 1) * (ProjGenLinGroup.mk B₁)⁻¹) *
          (ProjGenLinGroup.mk B₁ * φ (.sr 0) * (ProjGenLinGroup.mk B₁)⁻¹)⁻¹
        = ProjGenLinGroup.mk B₁ * (φ (.sr 0) * φ (.r 1) * (φ (.sr 0))⁻¹) *
            (ProjGenLinGroup.mk B₁)⁻¹ := by group
      _ = ProjGenLinGroup.mk B₁ * (φ (.r 1))⁻¹ * (ProjGenLinGroup.mk B₁)⁻¹ := hmap
      _ = (ProjGenLinGroup.mk B₁ * φ (.r 1) * (ProjGenLinGroup.mk B₁)⁻¹)⁻¹ := by group
  obtain ⟨hH00, hH11, hH01_ne, hH10_ne⟩ := antiDiag_of_conj_diag_inv hω_ne (hω.ne_one (by omega))
    (hω.pow_ne_one_of_pos_of_lt (by omega) (by omega)) H hpgl_rel
  let p : ℂ := (H : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  let q : ℂ := (H : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  obtain ⟨s, hs_sq⟩ := exists_sq_complex (p * q⁻¹)
  have hs_ne : s ≠ 0 := fun hz ↦
    mul_ne_zero hH01_ne (inv_ne_zero hH10_ne)
      (by rw [hz, zero_pow (by omega)] at hs_sq; exact hs_sq.symm)
  let D : GL (Fin 2) ℂ := cyclicGenMatrix s hs_ne
  let B : GL (Fin 2) ℂ := D * B₁
  have hD_comm : D * cyclicGenMatrix ω hω_ne * D⁻¹ = cyclicGenMatrix ω hω_ne := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, coe_cyclicGenMatrix, coe_cyclicGenMatrix,
      coe_cyclicGenMatrix_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hs_ne]
  have hD_H : ProjGenLinGroup.mk D * ProjGenLinGroup.mk H * (ProjGenLinGroup.mk D)⁻¹ =
      ProjGenLinGroup.mk dihedralReflMatrix := by
    rw [← map_inv, ← map_mul, ← map_mul, ProjGenLinGroup.mk_eq_mk_iff]
    have hsq_ne : (s * q)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hs_ne hH10_ne)
    refine ⟨Units.mk0 (s * q)⁻¹ hsq_ne, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, Units.val_mul, coe_cyclicGenMatrix, coe_cyclicGenMatrix_inv,
      GeneralLinearGroup.coe_scalar, coe_dihedralReflMatrix]
    have hp_eq : (H : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * s⁻¹ * (q⁻¹ * s⁻¹) = 1 := by
      have hpq : (H : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = s ^ 2 * q := by
        dsimp [p, q] at hs_sq ⊢
        rw [hs_sq, inv_mul_cancel_right₀ hH10_ne]
      rw [hpq]; dsimp [q]
      field_simp [hs_ne, hH10_ne]
    have hq_eq : s * (H : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (q⁻¹ * s⁻¹) = 1 := by
      dsimp [q]; field_simp [hs_ne, hH10_ne]
    ext i j; fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hH00]
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, hH00, hH11, _root_.mul_inv_rev] using hp_eq
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, hH00, hH11, _root_.mul_inv_rev] using hq_eq
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hH11]
  have hB_r1 : ProjGenLinGroup.mk B * φ (.r 1) * (ProjGenLinGroup.mk B)⁻¹ =
      dihedralPGLAction n ω hω (.r 1) := by
    rw [dihedralPGLAction_r_one]
    calc ProjGenLinGroup.mk (D * B₁) * φ (.r 1) * (ProjGenLinGroup.mk (D * B₁))⁻¹
        = ProjGenLinGroup.mk D * (ProjGenLinGroup.mk B₁ * φ (.r 1) * (ProjGenLinGroup.mk B₁)⁻¹) *
            (ProjGenLinGroup.mk D)⁻¹ := by simp only [map_mul]; group
      _ = ProjGenLinGroup.mk D * ProjGenLinGroup.mk (cyclicGenMatrix ω hω_ne) *
            (ProjGenLinGroup.mk D)⁻¹ := by rw [hB₁_r1]
      _ = ProjGenLinGroup.mk (cyclicGenMatrix ω hω_ne) := by
            rw [← map_inv, ← map_mul, ← map_mul, hD_comm]
  have hB_sr0 : ProjGenLinGroup.mk B * φ (.sr 0) * (ProjGenLinGroup.mk B)⁻¹ =
      dihedralPGLAction n ω hω (.sr 0) := by
    rw [dihedralPGLAction_sr_zero]
    calc ProjGenLinGroup.mk (D * B₁) * φ (.sr 0) * (ProjGenLinGroup.mk (D * B₁))⁻¹
        = ProjGenLinGroup.mk D * (ProjGenLinGroup.mk B₁ * φ (.sr 0) * (ProjGenLinGroup.mk B₁)⁻¹) *
            (ProjGenLinGroup.mk D)⁻¹ := by simp only [map_mul]; group
      _ = ProjGenLinGroup.mk D * ProjGenLinGroup.mk H * (ProjGenLinGroup.mk D)⁻¹ := by rw [← hH]
      _ = ProjGenLinGroup.mk dihedralReflMatrix := hD_H
  refine ⟨B, ω, hω, fun x ↦ ?_⟩
  cases x with
  | r i =>
    rw [← ZMod.natCast_zmod_val i, ← DihedralGroup.r_one_pow, map_pow, ← conj_pow, hB_r1,
      ← map_pow, DihedralGroup.r_one_pow]
  | sr i =>
    have hsr : DihedralGroup.sr i = DihedralGroup.sr 0 * (DihedralGroup.r 1) ^ i.val := by
      rw [DihedralGroup.r_one_pow, DihedralGroup.sr_mul_r, zero_add, ZMod.natCast_zmod_val]
    rw [hsr]
    calc ProjGenLinGroup.mk B * φ (.sr 0 * (.r 1) ^ i.val) * (ProjGenLinGroup.mk B)⁻¹
        = (ProjGenLinGroup.mk B * φ (.sr 0) * (ProjGenLinGroup.mk B)⁻¹) *
            (ProjGenLinGroup.mk B * φ (.r 1) ^ i.val * (ProjGenLinGroup.mk B)⁻¹) := by
              rw [map_mul φ, map_pow φ]; group
      _ = dihedralPGLAction n ω hω (.sr 0) * dihedralPGLAction n ω hω (.r 1) ^ i.val := by
              rw [← conj_pow, hB_sr0, hB_r1]
      _ = dihedralPGLAction n ω hω (.sr 0 * (.r 1) ^ i.val) := by rw [← map_pow, ← map_mul]

end DihedralAction

end Papers.arxiv_2402_13986
