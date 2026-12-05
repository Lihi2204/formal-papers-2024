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

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Maschke
public import Papers.arxiv_2402_13986.PGL2Actions

import Mathlib.Algebra.Central.Matrix
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.GroupTheory.Index.Comap
import TauCeti.GroupTheory.TriangleGroup.Polyhedral
import TauCeti.RingTheory.Semisimple.DoubleCentralizer

/-!
# Polyhedral Actions and Wedderburn Matrix Units on $\mathfrak{sl}_2(\mathbb{C})$

This module formalizes the representation theory of finite polyhedral subgroups
($A_4$, $S_4$, and $A_5$) of $\mathrm{PGL}_2(\mathbb{C})$ acting on the traceless Lie algebra
$\mathfrak{sl}_2(\mathbb{C})$. Specifically, we prove that whenever a finite group $G$ with no
abelian subgroup of index $\le 2$ (and in particular any group isomorphic to $A_4$, $S_4$, or
$A_5$) acts faithfully via $\varphi : G \to \mathrm{PGL}_2(\mathbb{C})$, the induced module
$\mathfrak{sl}_2(\mathbb{C})$ is an irreducible $\mathbb{C}G$-module, the representation
homomorphism $\mathbb{C}G \to M_3(\mathbb{C})$ in the standard basis
$(e_{11} - e_{22}, e_{12}, e_{21})$ is surjective, and $\mathbb{C}G$ admits a two-sided ideal
direct summand $e \cdot \mathbb{C}G \simeq M_3(\mathbb{C})$ spanned by matrix units
$\varepsilon_{ij}$ while $(1 - e) \cdot \mathbb{C}G = \ker(\rho)$ annihilates
$\mathfrak{sl}_2(\mathbb{C})$. Finally, we construct explicit faithful embeddings of $A_4$, $S_4$,
and $A_5$ into $\mathrm{PGL}_2(\mathbb{C})$.

## Main declarations

- `pglSl2Rep`, `pglSl2MatrixAlgHom`: the $\mathbb{C}G$-representation on
  $\mathfrak{sl}_2(\mathbb{C})$ and its $M_3(\mathbb{C})$ matrix algebra homomorphism in
  `sl2StdBasis`.
- `sl2_isSimpleModule_of_no_abelian_index_le_two`,
  `sl2_isSimpleModule_of_faithful_polyhedral`: irreducibility of
  $\mathfrak{sl}_2(\mathbb{C})$ under faithful actions of finite groups with no abelian subgroup
  of index $\le 2$, specialized to $A_4$, $S_4$, and $A_5$.
- `pglSl2Rep_asAlgebraHom_surjective`, `pglSl2MatrixAlgHom_surjective`:
  Burnside–Jacobson density surjectivity onto
  $\mathrm{End}_{\mathbb{C}}(\mathfrak{sl}_2(\mathbb{C}))$ and $M_3(\mathbb{C})$.
- `exists_wedderburn_matrixUnits_sl2`: Wedderburn two-sided ideal splitting
  $\mathbb{C}G = J_0 \oplus M_3(\mathbb{C})$ with matrix units $\varepsilon_{ij}$.
- `exists_faithful_pgl2_polyhedral`: joint existence of faithful embeddings of $A_4$, $S_4$,
  and $A_5$ into $\mathrm{PGL}_2(\mathbb{C})$.

## Source correspondence

- The groups $A_4$, $A_5$, and $S_4$ (irreducibility lemma and matrix-unit action formulas) in
  `arXiv:2402.13986v1`.
-/

@[expose] public section

open scoped MatrixGroups MonoidAlgebra

namespace Papers.arxiv_2402_13986

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Irreducibility of $\mathfrak{sl}_2(\mathbb{C})$ and Wedderburn Matrix Units -/

section PolyhedralIrreducibility

/-- The representation of a group $G$ on $\mathfrak{sl}_2(\mathbb{C})$ induced by a homomorphism
$\varphi : G \to \mathrm{PGL}_2(\mathbb{C})$. -/
noncomputable def pglSl2Rep {G : Type*} [Group G] (φ : G →* PGL(2, ℂ)) :
    Representation ℂ G (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (pglAdjointHom.comp φ)

/-- Defining formula for `pglSl2Rep`. -/
theorem pglSl2Rep_def {G : Type*} [Group G] (φ : G →* PGL(2, ℂ)) :
    pglSl2Rep φ =
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (pglAdjointHom.comp φ) := rfl

@[simp, grind =]
theorem coe_pglSl2Rep_apply {G : Type*} [Group G] (φ : G →* PGL(2, ℂ)) (g : G)
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    ((pglSl2Rep φ g X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      pglConjHom (φ g) X.1 := rfl

/-- The $\mathbb{C}$-algebra homomorphism $\mathbb{C}G \to M_3(\mathbb{C})$ expressing the action
of $\mathbb{C}G$ on $\mathfrak{sl}_2(\mathbb{C})$ in the standard basis `sl2StdBasis`. -/
noncomputable def pglSl2MatrixAlgHom {G : Type*} [Group G] (φ : G →* PGL(2, ℂ)) :
    MonoidAlgebra ℂ G →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  (LinearMap.toMatrixAlgEquiv sl2StdBasis).toAlgHom.comp
    (pglSl2Rep φ).asAlgebraHom

/-- Defining formula for `pglSl2MatrixAlgHom`. -/
theorem pglSl2MatrixAlgHom_def {G : Type*} [Group G] (φ : G →* PGL(2, ℂ)) :
    pglSl2MatrixAlgHom φ =
      (LinearMap.toMatrixAlgEquiv sl2StdBasis).toAlgHom.comp
        (pglSl2Rep φ).asAlgebraHom := rfl

@[simp, grind =]
theorem toLin_pglSl2MatrixAlgHom {G : Type*} [Group G] (φ : G →* PGL(2, ℂ))
    (r : MonoidAlgebra ℂ G) :
    Matrix.toLinAlgEquiv sl2StdBasis (pglSl2MatrixAlgHom φ r) =
      (pglSl2Rep φ).asAlgebraHom r := by
  rw [pglSl2MatrixAlgHom_def, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    Matrix.toLinAlgEquiv_toMatrixAlgEquiv]

private noncomputable def sl2TraceForm :
    LinearMap.BilinForm ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) where
  toFun X :=
    { toFun := fun Y ↦ (X.1 * Y.1).trace
      map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.trace_smul] }
  map_add' _ _ := by ext Y; simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' _ _ := by ext Y; simp [Matrix.trace_smul]

private lemma sl2TraceForm_apply (X Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    sl2TraceForm X Y = (X.1 * Y.1).trace := rfl

private lemma sl2TraceForm_separating (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    (hX : ∀ Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ, sl2TraceForm X Y = 0) : X = 0 := by
  apply Subtype.ext
  have htr : X.1 0 0 + X.1 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp X.2
  have h0 : X.1 0 0 + -X.1 1 1 = 0 := by
    simpa [sl2TraceForm_apply, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
      using hX (sl2StdBasis 0)
  have h1 : X.1 1 0 = 0 := by
    simpa [sl2TraceForm_apply, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
      using hX (sl2StdBasis 1)
  have h2 : X.1 0 1 = 0 := by
    simpa [sl2TraceForm_apply, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
      using hX (sl2StdBasis 2)
  have hX00 : X.1 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * htr
  have hX11 : X.1 1 1 = 0 := by linear_combination -(1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * htr
  ext i j; fin_cases i <;> fin_cases j <;> simp_all

private lemma sl2TraceForm_nondegenerate : sl2TraceForm.Nondegenerate :=
  ⟨sl2TraceForm_separating, fun Y hY ↦ sl2TraceForm_separating Y fun X ↦ by
    rw [sl2TraceForm_apply, Matrix.trace_mul_comm]; exact hY X⟩

private lemma sl2TraceForm_pgl_invariant (g : PGL(2, ℂ))
    (X Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    sl2TraceForm (pglAdjointHom g X) (pglAdjointHom g Y) = sl2TraceForm X Y := by
  induction g using ProjGenLinGroup.induction_on with | mk B =>
  simp only [sl2TraceForm_apply, coe_pglAdjointHom_apply, pglConjHom_mk_apply]
  have hmul : (B : Matrix (Fin 2) (Fin 2) ℂ) * X.1 * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *
      ((B : Matrix (Fin 2) (Fin 2) ℂ) * Y.1 * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) =
      (B : Matrix (Fin 2) (Fin 2) ℂ) * (X.1 * Y.1) * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc (B : Matrix (Fin 2) (Fin 2) ℂ) * X.1 * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *
          ((B : Matrix (Fin 2) (Fin 2) ℂ) * Y.1 * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ))
        = (B : Matrix (Fin 2) (Fin 2) ℂ) * X.1 *
            ((↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ)) * Y.1 *
            (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by simp only [Matrix.mul_assoc]
      _ = (B : Matrix (Fin 2) (Fin 2) ℂ) * X.1 * Y.1 * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [B.inv_mul, Matrix.mul_one]
      _ = (B : Matrix (Fin 2) (Fin 2) ℂ) * (X.1 * Y.1) * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
            simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, B.inv_mul, Matrix.one_mul]

private lemma sl2_normal_form_of_ne_zero {X : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : X.trace = 0) (hX : X ≠ 0) :
    (X.det = 0 ∧ ∃ B : GL (Fin 2) ℂ,
      (B : Matrix (Fin 2) (Fin 2) ℂ) * X * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.of ![![(0 : ℂ), 1], ![0, 0]]) ∨
    (X.det ≠ 0 ∧ ∃ (B : GL (Fin 2) ℂ) (μ : ℂ), μ ≠ 0 ∧
      (B : Matrix (Fin 2) (Fin 2) ℂ) * X * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) =
        μ • Matrix.of ![![(1 : ℂ), 0], ![0, -1]]) := by
  by_cases hdet : X.det = 0
  · left; refine ⟨hdet, ?_⟩
    have hex₂ : ∃ v₂ : Fin 2 → ℂ, X.mulVec v₂ ≠ 0 := by
      by_contra hall; push Not at hall; apply hX
      ext i j; simpa [Matrix.mulVec_single] using congr_fun (hall (Pi.single j 1)) i
    obtain ⟨u, hu⟩ := hex₂
    have hXsq : X * X = 0 := by simpa [htr, hdet] using mat2_cayley_hamilton X
    let w₁ : Fin 2 → ℂ := X.mulVec u
    have hw₁_ker : X.mulVec w₁ = 0 := by rw [Matrix.mulVec_mulVec, hXsq, Matrix.zero_mulVec]
    have hdetP : (Matrix.of ![w₁, u]).transpose.det ≠ 0 := by
      rw [Matrix.det_transpose]; intro hd0
      obtain ⟨c, hcne, hc0⟩ :=
        exists_eigenvector_of_det_zero (by rw [Matrix.det_transpose]; exact hd0)
      have hlin : c 0 • w₁ + c 1 • u = 0 := by
        ext i; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congr_fun hc0 i
      have hXu : X.mulVec (c 0 • w₁ + c 1 • u) = 0 := by rw [hlin, Matrix.mulVec_zero]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw₁_ker, smul_zero, zero_add,
        Matrix.mulVec_smul] at hXu
      have hc1 : c 1 = 0 := (smul_eq_zero.mp hXu).resolve_right hu
      rw [hc1, zero_smul, add_zero] at hlin
      have hc0z : c 0 = 0 := (smul_eq_zero.mp hlin).resolve_right hu
      exact hcne (by ext i; fin_cases i <;> assumption)
    let P : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![w₁, u]).transpose hdetP
    have hXP : X * (P : Matrix (Fin 2) (Fin 2) ℂ) =
        (P : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.of ![![(0 : ℂ), 1], ![0, 0]] := by
      ext i j; fin_cases j
      · simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          congr_fun hw₁_ker i
      · simp [P, w₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ⟨P⁻¹, by
      rw [inv_inv, Matrix.mul_assoc, hXP, ← Matrix.mul_assoc, P.inv_mul, Matrix.one_mul]⟩
  · right; refine ⟨hdet, ?_⟩
    obtain ⟨μ, hμ⟩ := exists_sq_complex (-X.det)
    have hμ_ne : μ ≠ 0 := fun hz ↦
      hdet (neg_eq_zero.mp (by rw [hz, zero_pow (by omega)] at hμ; exact hμ.symm))
    have hne : μ ≠ -μ := fun h ↦ hμ_ne (by linear_combination (1 / 2 : ℂ) * h)
    obtain ⟨B, hB⟩ := diagonalize_of_distinct_eigenvalues (l₁ := μ) (l₂ := -μ)
      (by rw [htr]; ring) (by linear_combination -hμ) hne
    exact ⟨B, μ, hμ_ne, hB.trans (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩

private lemma comm_of_finite_stabilizer_e12 {G : Type*} [Group G] [Finite G]
    {ψ : G →* PGL(2, ℂ)} (hψ : Function.Injective ψ)
    (hscale : ∀ g : G, ∃ c : ℂ,
      pglConjHom (ψ g) (Matrix.of ![![(0 : ℂ), 1], ![0, 0]]) =
        c • Matrix.of ![![(0 : ℂ), 1], ![0, 0]]) :
    ∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁ := by
  have hupper : ∀ g : G, ∀ B : GL (Fin 2) ℂ, ProjGenLinGroup.mk B = ψ g →
      (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    intro g B hB; obtain ⟨c, hc⟩ := hscale g
    rw [← hB, pglConjHom_mk_apply, Units.mul_inv_eq_iff_eq_mul] at hc
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hc 1) 1
  have hinv_up : ∀ B : GL (Fin 2) ℂ, (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 →
      (B : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 ∧ (B : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 ∧
      (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
      (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = ((B : Matrix (Fin 2) (Fin 2) ℂ) 0 0)⁻¹ ∧
      (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = ((B : Matrix (Fin 2) (Fin 2) ℂ) 1 1)⁻¹ := by
    intro B h10
    have hd : (B : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (B : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
      simpa [Matrix.det_fin_two, h10] using B.det.ne_zero
    have h00 := left_ne_zero_of_mul hd; have h11 := right_ne_zero_of_mul hd
    have eq10 := congr_fun (congr_fun B.mul_inv 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, zero_mul, zero_add,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at eq10
    have hi10 := (mul_eq_zero.mp eq10).resolve_left h11
    have eq00 := congr_fun (congr_fun B.mul_inv 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hi10, mul_zero, add_zero,
      Matrix.one_apply_eq] at eq00
    have eq11 := congr_fun (congr_fun B.mul_inv 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, zero_mul, zero_add,
      Matrix.one_apply_eq] at eq11
    exact ⟨h00, h11, hi10, (inv_eq_of_mul_eq_one_right eq00).symm,
      (inv_eq_of_mul_eq_one_right eq11).symm⟩
  intro g₁ g₂
  obtain ⟨B₁, hB₁⟩ := ProjGenLinGroup.mk_surjective (ψ g₁)
  obtain ⟨B₂, hB₂⟩ := ProjGenLinGroup.mk_surjective (ψ g₂)
  have h10_1 := hupper g₁ B₁ hB₁; have h10_2 := hupper g₂ B₂ hB₂
  obtain ⟨hB₁00, hB₁11, hi₁10, hi₁00, hi₁11⟩ := hinv_up B₁ h10_1
  obtain ⟨hB₂00, hB₂11, hi₂10, hi₂00, hi₂11⟩ := hinv_up B₂ h10_2
  simp only [Matrix.coe_units_inv] at hi₁10 hi₁00 hi₁11 hi₂10 hi₂00 hi₂11
  let C : GL (Fin 2) ℂ := B₁ * B₂ * B₁⁻¹ * B₂⁻¹
  have hC_unip : ∃ t : ℂ,
      (C : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![(1 : ℂ), t], ![0, 1]] := by
    refine ⟨(C : Matrix (Fin 2) (Fin 2) ℂ) 0 1, ?_⟩
    have hCval : (C : Matrix (Fin 2) (Fin 2) ℂ) =
        (B₁ : Matrix (Fin 2) (Fin 2) ℂ) * (B₂ : Matrix (Fin 2) (Fin 2) ℂ) *
          (↑B₁⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * (↑B₂⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    ext i j; fin_cases i <;> fin_cases j
    · rw [hCval]
      simp [Matrix.mul_apply, Fin.sum_univ_two, h10_2, hi₁10, hi₂10, hi₁00, hi₂00]
      field_simp
    · simp
    · rw [hCval]; simp [Matrix.mul_apply, Fin.sum_univ_two, h10_1, h10_2, hi₁10, hi₂10]
    · rw [hCval]
      simp [Matrix.mul_apply, Fin.sum_univ_two, h10_1, h10_2, hi₁10, hi₁11, hi₂11]
      field_simp
  obtain ⟨t, ht⟩ := hC_unip
  let cG : G := g₁ * g₂ * g₁⁻¹ * g₂⁻¹
  have hcG_mk : ProjGenLinGroup.mk C = ψ cG := by simp [C, cG, map_mul, map_inv, hB₁, hB₂]
  have hCm : ProjGenLinGroup.mk (C ^ orderOf cG) = 1 := by
    rw [map_pow, hcG_mk, ← map_pow, pow_orderOf_eq_one, map_one]
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hCm
  obtain ⟨s, hs⟩ := hCm
  have hCpow : ∀ k : ℕ, ((C ^ k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(1 : ℂ), (k : ℂ) * t], ![0, 1]] := fun k ↦ by
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, Units.val_mul, ih, ht]
      ext i j; (fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]); ring
  rw [hCpow (orderOf cG)] at hs
  have ht0 : t = 0 := by
    have h01 := congr_fun (congr_fun hs 0) 1
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    exact (mul_eq_zero.mp h01.symm).resolve_left (Nat.cast_ne_zero.mpr (orderOf_pos cG).ne')
  have hC1 : C = 1 := by
    apply Units.ext; rw [ht, ht0]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcG1 : g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = 1 := hψ (by rw [← hcG_mk, hC1, map_one, map_one])
  calc g₁ * g₂ = g₁ * g₂ * g₁⁻¹ * g₂⁻¹ * g₂ * g₁ := by group
    _ = 1 * g₂ * g₁ := by rw [hcG1]
    _ = g₂ * g₁ := by group

private lemma exists_abelian_index_le_two_of_stabilizer_h {G : Type*} [Group G]
    {ψ : G →* PGL(2, ℂ)} (hψ : Function.Injective ψ)
    (hscale : ∀ g : G, ∃ c : ℂ,
      pglConjHom (ψ g) (Matrix.of ![![(1 : ℂ), 0], ![0, -1]]) =
        c • Matrix.of ![![(1 : ℂ), 0], ![0, -1]]) :
    ∃ H : Subgroup G, H.index ≤ 2 ∧ IsMulCommutative H := by
  let h0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![0, -1]]
  have hc_prop : ∀ g : G, pglConjHom (ψ g) h0 = (pglConjHom (ψ g) h0 0 0) • h0 ∧
      (pglConjHom (ψ g) h0 0 0 = 1 ∨ pglConjHom (ψ g) h0 0 0 = -1) := by
    intro g; obtain ⟨c, hc⟩ := hscale g
    have hc00 : pglConjHom (ψ g) h0 0 0 = c := by rw [hc]; simp
    rw [← hc00] at hc; refine ⟨hc, ?_⟩
    have hsq : h0 * h0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h0, Matrix.mul_apply, Fin.sum_univ_two]
    have hgsq : pglConjHom (ψ g) h0 * pglConjHom (ψ g) h0 = 1 := by rw [← map_mul, hsq, map_one]
    rw [hc, smul_mul_smul_comm, hsq] at hgsq
    have h00 := congr_fun (congr_fun hgsq 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact sq_eq_one_iff.mp (by rw [sq]; exact h00)
  let χ : G →* ℂˣ :=
    { toFun := fun g ↦ Units.mk0 (pglConjHom (ψ g) h0 0 0) (by
        rcases (hc_prop g).2 with h1 | hm1
        · simp [h1]
        · simp [hm1])
      map_one' := by ext; simp [h0]
      map_mul' := fun g₁ g₂ ↦ by
        ext; simp only [Units.val_mul, Units.val_mk0, map_mul, AlgEquiv.mul_apply]
        rw [(hc_prop g₂).1, map_smul, (hc_prop g₁).1]; simp [h0, mul_comm] }
  let H : Subgroup G := χ.ker
  have hH_idx : H.index ≤ 2 := by
    rw [Subgroup.index_ker]
    have hsub : (χ.range : Set ℂˣ) ⊆ {1, -1} := by
      rintro u ⟨g, rfl⟩; rcases (hc_prop g).2 with h1 | hm1
      · left; ext; exact h1
      · right; ext; exact hm1
    exact (Nat.card_mono (Set.toFinite _) hsub).trans
      (by rw [Nat.card_coe_set_eq]; exact (Set.ncard_insert_le 1 {-1}).trans (by simp))
  refine ⟨H, hH_idx, ⟨⟨fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ Subtype.ext ?_⟩⟩⟩
  have hdiag : ∀ g ∈ H, ∀ B : GL (Fin 2) ℂ, ProjGenLinGroup.mk B = ψ g →
      (B : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![(B : Matrix (Fin 2) (Fin 2) ℂ) 0 0,
          (B : Matrix (Fin 2) (Fin 2) ℂ) 1 1] := by
    intro g hg B hB
    have hfix : pglConjHom (ψ g) h0 = h0 := by
      have hg0 : pglConjHom (ψ g) h0 0 0 = 1 := congrArg Units.val hg
      rw [(hc_prop g).1, hg0, one_smul]
    rw [← hB, pglConjHom_mk_apply, Units.mul_inv_eq_iff_eq_mul] at hfix
    have h01 := congr_fun (congr_fun hfix 0) 1; have h10 := congr_fun (congr_fun hfix 1) 0
    simp only [h0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg,
      one_mul, neg_mul] at h01 h10
    have hb01 : (B : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by linear_combination -(1 / 2 : ℂ) * h01
    have hb10 : (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by linear_combination (1 / 2 : ℂ) * h10
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb01, hb10]
  obtain ⟨B₁, hB₁⟩ := ProjGenLinGroup.mk_surjective (ψ g₁)
  obtain ⟨B₂, hB₂⟩ := ProjGenLinGroup.mk_surjective (ψ g₂)
  have hd₁ := hdiag g₁ hg₁ B₁ hB₁
  have hd₂ := hdiag g₂ hg₂ B₂ hB₂
  have hcommB : B₁ * B₂ = B₂ * B₁ := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hd₁, hd₂, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  change g₁ * g₂ = g₂ * g₁
  exact hψ (by rw [map_mul, map_mul, ← hB₁, ← hB₂, ← map_mul, ← map_mul, hcommB])

/-- **General irreducibility criterion for $\mathfrak{sl}_2(\mathbb{C})$**: if $G$ is a finite
group acting faithfully via $\varphi : G \to \mathrm{PGL}_2(\mathbb{C})$ and $G$ has no abelian
subgroup of index $\le 2$, then $\mathfrak{sl}_2(\mathbb{C})$ is an irreducible
$\mathbb{C}G$-module. -/
theorem sl2_isSimpleModule_of_no_abelian_index_le_two {G : Type*} [Group G] [Finite G]
    {φ : G →* PGL(2, ℂ)} (hφ : Function.Injective φ)
    (hno : ∀ H : Subgroup G, H.index ≤ 2 → ¬IsMulCommutative H) :
    IsSimpleModule ℂ[G] (pglSl2Rep φ).asModule := by
  rw [← Representation.irreducible_iff_isSimpleModule_asModule]
  have hfin3 : Module.finrank ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) = 3 :=
    (Module.finrank_eq_card_basis sl2StdBasis).trans (Fintype.card_fin 3)
  have hnt : Nontrivial (Subrepresentation (pglSl2Rep φ)) :=
    ⟨⟨⊥, ⊤, fun h ↦ by
      have hsub : (⊥ : Submodule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) = ⊤ :=
        congrArg Subrepresentation.toSubmodule h
      have hf := congrArg (fun M : Submodule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) ↦
        Module.finrank ℂ M) hsub
      simp [hfin3] at hf⟩⟩
  refine ⟨fun W ↦ ?_⟩
  by_contra hproper; push Not at hproper; obtain ⟨hWbot, hWtop⟩ := hproper
  have hWbot' : W.toSubmodule ≠ ⊥ := fun h ↦ hWbot (Subrepresentation.toSubmodule_injective h)
  have hWtop' : W.toSubmodule ≠ ⊤ := fun h ↦ hWtop (Subrepresentation.toSubmodule_injective h)
  have hpos : 0 < Module.finrank ℂ W.toSubmodule := by
    have : Nontrivial W.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hWbot'
    exact Module.finrank_pos
  have hlt3 : Module.finrank ℂ W.toSubmodule < 3 :=
    lt_of_le_of_ne (hfin3 ▸ Submodule.finrank_le W.toSubmodule) fun h3 ↦
      hWtop' (Submodule.eq_top_of_finrank_eq (h3.trans hfin3.symm))
  have hex_line : ∃ L : Submodule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ),
      Module.finrank ℂ L = 1 ∧ ∀ g : G, ∀ x ∈ L, pglSl2Rep φ g x ∈ L := by
    interval_cases hdim : Module.finrank ℂ W.toSubmodule
    · exact ⟨W.toSubmodule, hdim, fun g x hx ↦ W.apply_mem_toSubmodule g hx⟩
    · refine ⟨sl2TraceForm.orthogonal W.toSubmodule, ?_, ?_⟩
      · rw [LinearMap.BilinForm.finrank_orthogonal sl2TraceForm_nondegenerate, hfin3, hdim]
      · intro g x hx y hy
        have h0 : sl2TraceForm (pglSl2Rep φ g⁻¹ y) x = 0 := hx _ (W.apply_mem_toSubmodule g⁻¹ hy)
        have hinv := sl2TraceForm_pgl_invariant (φ g) (pglSl2Rep φ g⁻¹ y) x
        have hg_cancel : pglAdjointHom (φ g) (pglSl2Rep φ g⁻¹ y) = y := by
          change pglAdjointHom (φ g) (pglAdjointHom (φ g⁻¹) y) = y
          simp
        exact (hg_cancel ▸ hinv).trans h0
  obtain ⟨L, hLdim, hLinv⟩ := hex_line
  obtain ⟨X₀_sub, hX₀_sub_ne, hX₀_sub_span⟩ := finrank_eq_one_iff'.mp hLdim
  let X₀ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := X₀_sub.1
  have hX₀_ne : X₀ ≠ 0 := fun h ↦ hX₀_sub_ne (Subtype.ext h)
  have hscale_X₀ : ∀ g : G, ∃ c : ℂ, pglConjHom (φ g) X₀.1 = c • X₀.1 := fun g ↦ by
    obtain ⟨c, hc⟩ := hX₀_sub_span ⟨pglSl2Rep φ g X₀, hLinv g X₀ X₀_sub.2⟩
    exact ⟨c, (congrArg Subtype.val (congrArg Subtype.val hc)).symm⟩
  rcases sl2_normal_form_of_ne_zero (LieAlgebra.SpecialLinear.mem_sl_iff.mp X₀.2)
    (fun h ↦ hX₀_ne (Subtype.ext h)) with ⟨-, B, hB⟩ | ⟨-, B, μ, hμ, hB⟩
  · let ψ : G →* PGL(2, ℂ) := (MulAut.conj (ProjGenLinGroup.mk B)).toMonoidHom.comp φ
    have hψ : Function.Injective ψ := (MulAut.conj _).injective.comp hφ
    have hscale_e12 : ∀ g : G, ∃ c : ℂ,
        pglConjHom (ψ g) (Matrix.of ![![(0 : ℂ), 1], ![0, 0]]) =
          c • Matrix.of ![![(0 : ℂ), 1], ![0, 0]] := fun g ↦ by
      obtain ⟨c, hc⟩ := hscale_X₀ g
      have hψB : ψ g * ProjGenLinGroup.mk B = ProjGenLinGroup.mk B * φ g := by
        simp [ψ, MulAut.conj_apply, mul_assoc]
      have hconj : pglConjHom (ψ g) (pglConjHom (ProjGenLinGroup.mk B) X₀.1) =
          pglConjHom (ProjGenLinGroup.mk B) (pglConjHom (φ g) X₀.1) := by
        rw [← AlgEquiv.mul_apply, ← map_mul, hψB, map_mul, AlgEquiv.mul_apply]
      rw [pglConjHom_mk_apply, hB] at hconj
      exact ⟨c, by rw [hconj, hc, map_smul, pglConjHom_mk_apply, hB]⟩
    have hcomm := comm_of_finite_stabilizer_e12 hψ hscale_e12
    exact hno ⊤ (by simp) ⟨⟨fun a b ↦ Subtype.ext (hcomm a.1 b.1)⟩⟩
  · let ψ : G →* PGL(2, ℂ) := (MulAut.conj (ProjGenLinGroup.mk B)).toMonoidHom.comp φ
    have hψ : Function.Injective ψ := (MulAut.conj _).injective.comp hφ
    have hscale_h : ∀ g : G, ∃ c : ℂ,
        pglConjHom (ψ g) (Matrix.of ![![(1 : ℂ), 0], ![0, -1]]) =
          c • Matrix.of ![![(1 : ℂ), 0], ![0, -1]] := fun g ↦ by
      obtain ⟨c, hc⟩ := hscale_X₀ g
      have hψB : ψ g * ProjGenLinGroup.mk B = ProjGenLinGroup.mk B * φ g := by
        simp [ψ, MulAut.conj_apply, mul_assoc]
      have hconj : pglConjHom (ψ g) (pglConjHom (ProjGenLinGroup.mk B) X₀.1) =
          pglConjHom (ProjGenLinGroup.mk B) (pglConjHom (φ g) X₀.1) := by
        rw [← AlgEquiv.mul_apply, ← map_mul, hψB, map_mul, AlgEquiv.mul_apply]
      rw [pglConjHom_mk_apply, hB, map_smul, hc, map_smul, pglConjHom_mk_apply, hB,
        smul_comm c μ] at hconj
      exact ⟨c, smul_right_injective _ hμ hconj⟩
    obtain ⟨H, hH_idx, hH_comm⟩ := exists_abelian_index_le_two_of_stabilizer_h hψ hscale_h
    exact hno H hH_idx hH_comm

private lemma a4_no_abelian_index_le_two (H : Subgroup (alternatingGroup (Fin 4)))
    (hH : H.index ≤ 2) : ¬IsMulCommutative H := by
  have hpos : 0 < H.index := H.index_pos
  interval_cases hidx : H.index
  · rw [Subgroup.index_eq_one.mp hidx]; intro hcomm
    let g₁ : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let g₂ : alternatingGroup (Fin 4) :=
      ⟨([0, 1, 2] : List (Fin 4)).formPerm, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have heq : g₁.1 * g₂.1 = g₂.1 * g₁.1 :=
      congrArg Subtype.val (congrArg Subtype.val (hcomm.is_comm.comm ⟨g₁, trivial⟩ ⟨g₂, trivial⟩))
    revert heq; decide
  · exfalso
    have hnorm : H.Normal := Subgroup.normal_of_index_eq_two hidx
    have hcardG : Nat.card (alternatingGroup (Fin 4)) = 12 :=
      alternatingGroup.card_of_card_eq_four (by simp)
    have hcardH : Nat.card H = 6 := by
      have hm := H.card_mul_index; rw [hidx, hcardG] at hm; omega
    have hexp : ∀ z : alternatingGroup (Fin 4) ⧸ H, z ^ 2 = 1 := fun z ↦ by
      rw [← (hidx : Nat.card (alternatingGroup (Fin 4) ⧸ H) = 2)]; exact pow_card_eq_one'
    have hcomm_le : commutator (alternatingGroup (Fin 4)) ≤ H := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨x, y, rfl⟩
      rw [SetLike.mem_coe, ← QuotientGroup.ker_mk' H, MonoidHom.mem_ker, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      set a := QuotientGroup.mk' H x; set b := QuotientGroup.mk' H y
      calc a * b = a * (a * b) ^ 2 * b := by rw [hexp (a * b), mul_one]
        _ = a ^ 2 * (b * a) * b ^ 2 := by simp only [sq]; group
        _ = b * a := by rw [hexp a, hexp b, one_mul, mul_one]
    have hk4_le : alternatingGroup.kleinFour (Fin 4) ≤ H := by
      rwa [alternatingGroup.kleinFour_eq_commutator (by simp)]
    have hk4_card : Nat.card (alternatingGroup.kleinFour (Fin 4)) = 4 :=
      alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
    have hdvd : 4 ∣ 6 := hk4_card ▸ hcardH ▸ Subgroup.card_dvd_of_le hk4_le
    omega

private lemma s4_no_abelian_index_le_two (H : Subgroup (Equiv.Perm (Fin 4)))
    (hH : H.index ≤ 2) : ¬IsMulCommutative H := by
  intro hcomm
  let K := H.comap (alternatingGroup (Fin 4)).subtype
  have hK_idx : K.index ≤ 2 := (H.index_comap_le (alternatingGroup (Fin 4)).subtype).trans hH
  refine a4_no_abelian_index_le_two K hK_idx ⟨⟨fun a b ↦ Subtype.ext (Subtype.ext ?_)⟩⟩
  have h := congrArg Subtype.val (hcomm.is_comm.comm ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩)
  exact h

private lemma a5_no_abelian_index_le_two (H : Subgroup (alternatingGroup (Fin 5)))
    (hH : H.index ≤ 2) : ¬IsMulCommutative H := by
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hpos : 0 < H.index := H.index_pos
  have hnorm : H.Normal := by
    interval_cases hidx : H.index
    · rw [Subgroup.index_eq_one.mp hidx]; infer_instance
    · exact Subgroup.normal_of_index_eq_two hidx
  rcases hsimple.eq_bot_or_eq_top_of_normal H with rfl | rfl
  · have hm := (alternatingGroup (Fin 5)).card_mul_index
    rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin,
      show Nat.factorial 5 = 120 by decide] at hm
    rw [Subgroup.index_bot] at hH; omega
  · rintro ⟨⟨hcomm⟩⟩
    let g₁ : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let g₂ : alternatingGroup (Fin 5) :=
      ⟨([0, 1, 2] : List (Fin 5)).formPerm, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have heq : g₁.1 * g₂.1 = g₂.1 * g₁.1 :=
      congrArg Subtype.val (congrArg Subtype.val (hcomm ⟨g₁, trivial⟩ ⟨g₂, trivial⟩))
    revert heq; decide

private lemma transfer_no_abelian_index_le_two {G K : Type*} [Group G] [Group K] [Finite K]
    {φ : G →* PGL(2, ℂ)} (hφ : Function.Injective φ) (e : G ≃* K)
    (hnoK : ∀ H : Subgroup K, H.index ≤ 2 → ¬IsMulCommutative H) :
    IsSimpleModule ℂ[G] (pglSl2Rep φ).asModule := by
  have : Finite G := Finite.of_equiv K e.symm.toEquiv
  refine sl2_isSimpleModule_of_no_abelian_index_le_two hφ fun H hH hcomm ↦ ?_
  let HK : Subgroup K := H.map e.toMonoidHom
  have heq : HK.index = H.index := by
    have h1 := Subgroup.index_comap HK e.toMonoidHom
    rw [Subgroup.comap_map_eq_self_of_injective e.injective H,
      MonoidHom.range_eq_top.mpr e.surjective, Subgroup.relIndex_top_right] at h1
    exact h1.symm
  refine hnoK HK (heq ▸ hH) ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
  obtain ⟨x, hx, ha⟩ := a.2; obtain ⟨y, hy, hb⟩ := b.2
  change (a : K) * (b : K) = (b : K) * (a : K)
  rw [← ha, ← hb, ← map_mul, ← map_mul]
  exact congrArg e (congrArg Subtype.val (hcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩))

/-- **Irreducibility of $\mathfrak{sl}_2(\mathbb{C})$ for $A_4$, $S_4$, and $A_5$**: whenever a
group $G$ isomorphic to $A_4$, $S_4$, or $A_5$ acts faithfully via
$\varphi : G \to \mathrm{PGL}_2(\mathbb{C})$, $\mathfrak{sl}_2(\mathbb{C})$ is an irreducible
$\mathbb{C}G$-module. -/
theorem sl2_isSimpleModule_of_faithful_polyhedral {G : Type*} [Group G]
    {φ : G →* PGL(2, ℂ)} (hφ : Function.Injective φ)
    (hG : Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
          Nonempty (G ≃* Equiv.Perm (Fin 4)) ∨
          Nonempty (G ≃* alternatingGroup (Fin 5))) :
    IsSimpleModule ℂ[G] (pglSl2Rep φ).asModule := by
  rcases hG with h | h | h
  · exact h.elim fun e ↦ transfer_no_abelian_index_le_two hφ e a4_no_abelian_index_le_two
  · exact h.elim fun e ↦ transfer_no_abelian_index_le_two hφ e s4_no_abelian_index_le_two
  · exact h.elim fun e ↦ transfer_no_abelian_index_le_two hφ e a5_no_abelian_index_le_two

/-- **Burnside–Jacobson density surjectivity onto
$\mathrm{End}_{\mathbb{C}}(\mathfrak{sl}_2(\mathbb{C}))$**: whenever $\mathfrak{sl}_2(\mathbb{C})$
is an irreducible $\mathbb{C}G$-module under `pglSl2Rep φ`, the representation algebra
homomorphism $\mathbb{C}G \to \mathrm{End}_{\mathbb{C}}(\mathfrak{sl}_2(\mathbb{C}))$ is
surjective. -/
theorem pglSl2Rep_asAlgebraHom_surjective {G : Type*} [Group G] (φ : G →* PGL(2, ℂ))
    [IsSimpleModule ℂ[G] (pglSl2Rep φ).asModule] :
    Function.Surjective (pglSl2Rep φ).asAlgebraHom := by
  have hbij : Function.Bijective (algebraMap ℂ (Module.End ℂ[G] (pglSl2Rep φ).asModule)) :=
    IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ
  have hsurj := Algebra.lsmul_surjective_of_forall_end_eq_smul
    (R := ℂ[G]) (M := (pglSl2Rep φ).asModule) (K := ℂ) fun g ↦ by
      obtain ⟨c, rfl⟩ := hbij.surjective g
      exact ⟨c, fun m ↦ rfl⟩
  intro f; obtain ⟨r, hr⟩ := hsurj f
  exact ⟨r, LinearMap.ext fun x ↦ LinearMap.congr_fun hr x⟩

/-- Surjectivity of the matrix representation $\mathbb{C}G \to M_3(\mathbb{C})$ in the standard
basis `sl2StdBasis` when $\mathfrak{sl}_2(\mathbb{C})$ is irreducible. -/
theorem pglSl2MatrixAlgHom_surjective {G : Type*} [Group G] (φ : G →* PGL(2, ℂ))
    [IsSimpleModule ℂ[G] (pglSl2Rep φ).asModule] :
    Function.Surjective (pglSl2MatrixAlgHom φ) :=
  (LinearMap.toMatrixAlgEquiv sl2StdBasis).surjective.comp
    (pglSl2Rep_asAlgebraHom_surjective φ)

/-- **Wedderburn two-sided ideal splitting $\mathbb{C}G = J_0 \oplus M_3(\mathbb{C})$ and matrix
units $\varepsilon_{ij}$**: for any finite group $G$ acting via
$\varphi : G \to \mathrm{PGL}_2(\mathbb{C})$ such that $\mathfrak{sl}_2(\mathbb{C})$ is an
irreducible $\mathbb{C}G$-module, there exist a central idempotent $e \in \mathbb{C}G$ and matrix
units $\varepsilon_{ij} \in \mathbb{C}G$ ($i, j \in \mathrm{Fin}\,3$) such that $1 - e$ generates
the kernel ideal annihilating $\mathfrak{sl}_2(\mathbb{C})$, $\varepsilon_{ij}$ acts as the matrix
unit $E_{ij}$ in `sl2StdBasis`, and $\{\varepsilon_{ij}\}$ spans the
complementary two-sided ideal $e \cdot \mathbb{C}G$. -/
theorem exists_wedderburn_matrixUnits_sl2 {G : Type*} [Group G] [Finite G]
    (φ : G →* PGL(2, ℂ)) [IsSimpleModule ℂ[G] (pglSl2Rep φ).asModule] :
    ∃ (e : ℂ[G]) (ε : Fin 3 → Fin 3 → ℂ[G]),
      IsIdempotentElem e ∧
      (∀ a : ℂ[G], e * a = a * e) ∧
      (∀ a : ℂ[G], pglSl2MatrixAlgHom φ a = 0 ↔ a * e = 0) ∧
      (∀ i j : Fin 3, pglSl2MatrixAlgHom φ (ε i j) = Matrix.single i j 1) ∧
      (∀ i j k : Fin 3,
        (pglSl2Rep φ).asAlgebraHom (ε i j) (sl2StdBasis k) =
          if j = k then sl2StdBasis i else 0) ∧
      (∀ i j k l : Fin 3, ε i j * ε k l = if j = k then ε i l else 0) ∧
      (∑ i : Fin 3, ε i i) = e ∧
      (∀ i j : Fin 3, e * ε i j = ε i j ∧ ε i j * e = ε i j) ∧
      (∀ (a : ℂ[G]) (i j : Fin 3),
        a * ε i j ∈ Submodule.span ℂ (Set.range (Function.uncurry ε)) ∧
        ε i j * a ∈ Submodule.span ℂ (Set.range (Function.uncurry ε))) := by
  let ρ := pglSl2MatrixAlgHom φ
  have hρ_surj : Function.Surjective ρ := pglSl2MatrixAlgHom_surjective φ
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have : FiniteDimensional ℂ ℂ[G] := Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  obtain ⟨m, d, hd, ⟨E⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  let PType := ∀ b : Fin m, Matrix (Fin (d b)) (Fin (d b)) ℂ
  let ψ : PType →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ := ρ.comp E.symm.toAlgHom
  have hψ_surj : Function.Surjective ψ := hρ_surj.comp E.symm.surjective
  have hblock_zero_or_one : ∀ b : Fin m,
      ψ (Pi.single b (1 : Matrix (Fin (d b)) (Fin (d b)) ℂ)) = 0 ∨
      ψ (Pi.single b (1 : Matrix (Fin (d b)) (Fin (d b)) ℂ)) = 1 := by
    intro b
    have hidem : IsIdempotentElem (ψ (Pi.single b 1)) := by
      rw [IsIdempotentElem, ← map_mul, ← Pi.single_mul, one_mul]
    have hcent : ψ (Pi.single b 1) ∈ Subring.center (Matrix (Fin 3) (Fin 3) ℂ) := by
      rw [Subring.mem_center_iff]; intro M; obtain ⟨x, rfl⟩ := hψ_surj M
      rw [← map_mul, ← map_mul]; congr 1; funext k
      dsimp only [PType]; rw [Pi.mul_apply, Pi.mul_apply]
      by_cases hk : k = b
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rw [Matrix.subringCenter_eq_scalar_map, Subring.center_eq_top] at hcent
    obtain ⟨c, -, hc⟩ := hcent
    have hc_idem : c * c = c := by
      have h1 : Matrix.scalar (Fin 3) (c * c) = Matrix.scalar (Fin 3) c := by
        rw [map_mul, hc]; exact hidem
      simpa using congr_fun (congr_fun h1 0) 0
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hc_idem with rfl | rfl
    · left; rw [← hc, map_zero]
    · right; rw [← hc, map_one]
  have hex_b₀ : ∃ b₀ : Fin m, ψ (Pi.single b₀ (1 : Matrix (Fin (d b₀)) (Fin (d b₀)) ℂ)) = 1 := by
    by_contra hall; push Not at hall
    have hz : ∀ b : Fin m, ψ (Pi.single b 1) = 0 := fun b ↦
      (hblock_zero_or_one b).resolve_right (hall b)
    have hsum1 : (∑ b : Fin m, (Pi.single b (1 : Matrix (Fin (d b)) (Fin (d b)) ℂ) : PType)) =
        1 := by
      funext b; rw [Finset.sum_apply]; simp
    exact one_ne_zero (by rw [← map_one ψ, ← hsum1, map_sum]; simp [hz] :
      (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0)
  obtain ⟨b₀, hb₀⟩ := hex_b₀
  have hb_other : ∀ b : Fin m, b ≠ b₀ →
      ψ (Pi.single b (1 : Matrix (Fin (d b)) (Fin (d b)) ℂ)) = 0 := fun b hne ↦
    (hblock_zero_or_one b).resolve_right fun h1 ↦ one_ne_zero <| by
      have hmul0 : (Pi.single b (1 : Matrix (Fin (d b)) (Fin (d b)) ℂ) : PType) *
          Pi.single b₀ (1 : Matrix (Fin (d b₀)) (Fin (d b₀)) ℂ) = 0 := by
        funext k; by_cases hk : k = b
        · subst hk; simp [Pi.single_eq_of_ne hne]
        · simp [Pi.single_eq_of_ne hk]
      calc (1 : Matrix (Fin 3) (Fin 3) ℂ) = ψ (Pi.single b 1) * ψ (Pi.single b₀ 1) := by
              rw [h1, hb₀, mul_one]
        _ = 0 := by rw [← map_mul, hmul0, map_zero]
  have hψ_eq_coord : ∀ x : PType, ψ x = ψ (Pi.single b₀ (x b₀)) := fun x ↦ by
    have hx_sum : x = ∑ b : Fin m, (Pi.single b (x b) : PType) := by
      symm; funext k; rw [Finset.sum_apply]; simp
    conv_lhs => rw [hx_sum, map_sum]
    refine Finset.sum_eq_single b₀ (fun b _ hne ↦ ?_) (by simp)
    have hxb : (Pi.single b (x b) : PType) = Pi.single b 1 * Pi.single b (x b) := by
      rw [← Pi.single_mul, one_mul]
    rw [hxb, map_mul, hb_other b hne, zero_mul]
  let ψ₀ : Matrix (Fin (d b₀)) (Fin (d b₀)) ℂ →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun M ↦ ψ (Pi.single b₀ M)
      map_one' := hb₀
      map_mul' := fun M₁ M₂ ↦ by rw [Pi.single_mul, map_mul]
      map_zero' := by rw [Pi.single_zero, map_zero]
      map_add' := fun M₁ M₂ ↦ by rw [Pi.single_add, map_add]
      commutes' := fun c ↦ by
        have hc : (Pi.single b₀ (algebraMap ℂ (Matrix (Fin (d b₀)) (Fin (d b₀)) ℂ) c) : PType) =
            c • Pi.single b₀ (1 : Matrix (Fin (d b₀)) (Fin (d b₀)) ℂ) := by
          ext k; by_cases hk : k = b₀
          · subst hk; simp [Algebra.algebraMap_eq_smul_one]
          · simp [Pi.single_eq_of_ne hk]
        rw [hc, map_smul, hb₀, Algebra.algebraMap_eq_smul_one] }
  have hnz_b₀ : NeZero (d b₀) := hd b₀
  have hψ₀_bij : Function.Bijective ψ₀ :=
    ⟨ψ₀.toRingHom.injective,
      fun N ↦ by obtain ⟨x, rfl⟩ := hψ_surj N; exact ⟨x b₀, (hψ_eq_coord x).symm⟩⟩
  let eqv₀ : Matrix (Fin (d b₀)) (Fin (d b₀)) ℂ ≃ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    AlgEquiv.ofBijective ψ₀ hψ₀_bij
  let e : ℂ[G] := E.symm (Pi.single b₀ 1)
  let ε : Fin 3 → Fin 3 → ℂ[G] := fun i j ↦ E.symm (Pi.single b₀ (eqv₀.symm (Matrix.single i j 1)))
  have he_idem : IsIdempotentElem e := by
    rw [IsIdempotentElem, ← map_mul, ← Pi.single_mul, one_mul]
  have he_cent : ∀ a : ℂ[G], e * a = a * e := fun a ↦ E.injective <| by
    simp only [e, map_mul, AlgEquiv.apply_symm_apply]
    ext k; by_cases hk : k = b₀
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  have hρ_eq_ψE : ∀ a : ℂ[G], ρ a = ψ (E a) := fun a ↦ by simp [ψ]
  have hρ_ε : ∀ i j : Fin 3, ρ (ε i j) = Matrix.single i j 1 := fun i j ↦ by
    rw [hρ_eq_ψE]
    simp only [ε, AlgEquiv.apply_symm_apply]
    exact eqv₀.apply_symm_apply (Matrix.single i j 1)
  have hε_mul : ∀ i j k l : Fin 3, ε i j * ε k l = if j = k then ε i l else 0 := fun i j k l ↦ by
    dsimp [ε]; rw [← map_mul, ← Pi.single_mul, ← map_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  have hε_sum : (∑ i : Fin 3, ε i i) = e := by
    dsimp [ε, e]; rw [← map_sum]; congr 1
    have hs : (∑ i : Fin 3, (Pi.single b₀ (eqv₀.symm (Matrix.single i i 1)) : PType)) =
        Pi.single b₀ (∑ i : Fin 3, eqv₀.symm (Matrix.single i i 1)) := by
      funext k; by_cases hk : k = b₀
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rw [hs, ← map_sum, Matrix.sum_single_one, map_one]
  have he_ε : ∀ i j : Fin 3, e * ε i j = ε i j ∧ ε i j * e = ε i j := fun i j ↦
    ⟨by dsimp [e, ε]; rw [← map_mul, ← Pi.single_mul, one_mul],
     by dsimp [e, ε]; rw [← map_mul, ← Pi.single_mul, mul_one]⟩
  have hker : ∀ a : ℂ[G], ρ a = 0 ↔ a * e = 0 := fun a ↦ by
    have hae : E (a * e) = Pi.single b₀ (E a b₀) := by
      simp only [e, map_mul, AlgEquiv.apply_symm_apply]
      funext k; by_cases hk : k = b₀
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    have hρa : ρ a = eqv₀ (E a b₀) := by
      rw [hρ_eq_ψE, hψ_eq_coord (E a)]
      simp [eqv₀, ψ₀]
    rw [hρa, map_eq_zero_iff eqv₀ eqv₀.injective]
    exact ⟨fun h0 ↦ E.injective (by rw [hae, h0, Pi.single_zero, map_zero]),
      fun h0 ↦ by simpa [hae] using congr_fun (congrArg E h0) b₀⟩
  have hbasis_act : ∀ i j k : Fin 3,
      (pglSl2Rep φ).asAlgebraHom (ε i j) (sl2StdBasis k) =
        if j = k then sl2StdBasis i else 0 := fun i j k ↦ by
    rw [← toLin_pglSl2MatrixAlgHom, hρ_ε i j, Matrix.toLinAlgEquiv_self]
    by_cases hjk : j = k
    · subst hjk; simp [Matrix.single_apply]
    · simp [hjk]
  have hideal_mem : ∀ x : ℂ[G], x * e = x →
      x ∈ Submodule.span ℂ (Set.range (Function.uncurry ε)) := fun x hxe ↦ by
    have hxE : E x = Pi.single b₀ (E x b₀) := by
      rw [← hxe, map_mul]; simp only [e, AlgEquiv.apply_symm_apply]
      ext k; by_cases hk : k = b₀
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    let M : Matrix (Fin 3) (Fin 3) ℂ := eqv₀ (E x b₀)
    have hM : E x b₀ = ∑ i : Fin 3, ∑ j : Fin 3, M i j • eqv₀.symm (Matrix.single i j 1) :=
      eqv₀.injective <| by
        simp only [map_sum, map_smul, AlgEquiv.apply_symm_apply, Matrix.smul_single, smul_eq_mul,
          mul_one]
        exact Matrix.matrix_eq_sum_single M
    have hx_eq : x = ∑ i : Fin 3, ∑ j : Fin 3, M i j • ε i j := E.injective <| by
      rw [hxE, hM, map_sum]; simp only [map_sum, map_smul, ε, AlgEquiv.apply_symm_apply]
      ext k; by_cases hk : k = b₀
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  exact ⟨e, ε, he_idem, he_cent, hker, hρ_ε, hbasis_act, hε_mul, hε_sum, he_ε, fun a i j ↦
    ⟨hideal_mem (a * ε i j) (by rw [mul_assoc, (he_ε i j).2]),
     hideal_mem (ε i j * a) (by rw [mul_assoc, ← he_cent a, ← mul_assoc, (he_ε i j).2])⟩⟩

end PolyhedralIrreducibility

/-! ### 2. Explicit Faithful $\mathrm{PGL}_2(\mathbb{C})$-Actions for $A_4$, $S_4$, and $A_5$ -/

section PolyhedralWitnesses

private lemma perm4_eq_one_of_comm_threeCycles (σ : Equiv.Perm (Fin 4)) :
    σ * ([0, 1, 2] : List (Fin 4)).formPerm * σ⁻¹ * ([0, 1, 2] : List (Fin 4)).formPerm⁻¹ = 1 →
    σ * ([0, 1, 3] : List (Fin 4)).formPerm * σ⁻¹ * ([0, 1, 3] : List (Fin 4)).formPerm⁻¹ = 1 →
    σ = 1 := by
  revert σ; decide

private lemma perm4_even_conj_prod_eq_z2 (u : Equiv.Perm (Fin 4)) :
    Equiv.Perm.sign u = 1 → u ≠ 1 →
    ∃ g₁ g₂ : Equiv.Perm (Fin 4),
      (g₁ * u * g₁⁻¹) * (g₂ * u * g₂⁻¹) = ([0, 1, 3, 2] : List (Fin 4)).formPerm ^ 2 := by
  intro hu1 hu2
  have hex : ∃ g₁ ∈ ([1, Equiv.swap 2 3, Equiv.swap 1 2,
      ([0, 1, 3] : List (Fin 4)).formPerm] : List (Equiv.Perm (Fin 4))),
      ∃ g₂ ∈ ([1, Equiv.swap 2 3, Equiv.swap 1 2,
        ([0, 1, 3] : List (Fin 4)).formPerm] : List (Equiv.Perm (Fin 4))),
      (g₁ * u * g₁⁻¹) * (g₂ * u * g₂⁻¹) = ([0, 1, 3, 2] : List (Fin 4)).formPerm ^ 2 := by
    revert u hu1 hu2; decide
  obtain ⟨g₁, -, g₂, -, h⟩ := hex
  exact ⟨g₁, g₂, h⟩

private lemma exists_triangle_pgl2_hom {c : ℕ} {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1)
    (hζc : ζ ^ c = 1) :
    ∃ f : TauCeti.TriangleGroup 2 3 c →* PGL(2, ℂ),
      ∀ k : ℕ, ζ ^ k ≠ 1 → f (TauCeti.TriangleGroup.z 2 3 c ^ k) ≠ 1 := by
  let qMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -1 + ζ - ζ ^ 2], ![1, -ζ]]
  have hq_det : qMat.det = (1 - ζ) ^ 2 := by simp [qMat, Matrix.det_fin_two]; ring
  let Q : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero qMat
    (by rw [hq_det]; exact pow_ne_zero 2 (sub_ne_zero.mpr hζ1.symm))
  let Z : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![ζ, 1]) (by simp [hζ0])
  let P : GL (Fin 2) ℂ := (Z * Q)⁻¹
  have hp2 : ProjGenLinGroup.mk P ^ 2 = 1 := by
    have hzq2 : ProjGenLinGroup.mk (Z * Q) ^ 2 = 1 := by
      rw [← map_pow, ProjGenLinGroup.mk_eq_one,
        GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
      refine ⟨-qMat.det * ζ, ?_⟩
      rw [sq, Units.val_mul, Units.val_mul]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Z, Q, qMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [show P = (Z * Q)⁻¹ from rfl, map_inv, inv_pow, hzq2, inv_one]
  have hq_val : (Q : Matrix (Fin 2) (Fin 2) ℂ) = qMat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, qMat]
  have hq3 : ProjGenLinGroup.mk Q ^ 3 = 1 := by
    rw [← map_pow, ProjGenLinGroup.mk_eq_one,
      GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    refine ⟨-(1 - ζ) ^ 3, ?_⟩
    have hpow3 : ((Q ^ 3 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = qMat * (qMat * qMat) := by
      rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one,
        Units.val_mul, Units.val_mul, hq_val, Matrix.mul_assoc]
    rw [hpow3]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hZ_val : (Z : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![ζ, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
  have hzc : ProjGenLinGroup.mk Z ^ c = 1 := by
    rw [← map_pow, ProjGenLinGroup.mk_eq_one,
      GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    exact ⟨1, by
      rw [Units.val_pow_eq_pow_val, hZ_val, Matrix.diagonal_pow]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hζc]⟩
  have hrel : ProjGenLinGroup.mk Z * ProjGenLinGroup.mk Q * ProjGenLinGroup.mk P = 1 := by
    rw [← map_mul, ← map_mul, show Z * Q * P = 1 by simp [P], map_one]
  let f := TauCeti.TriangleGroup.lift _ _ _ hp2 hq3 hzc hrel
  refine ⟨f, fun k hk hfk ↦ hk ?_⟩
  rw [map_pow, TauCeti.TriangleGroup.lift_z _ _ _ hp2 hq3 hzc hrel, ← map_pow,
    ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hfk
  obtain ⟨s, hs⟩ := hfk
  rw [Units.val_pow_eq_pow_val, hZ_val, Matrix.diagonal_pow] at hs
  have hs1 : s = 1 := by simpa using congr_fun (congr_fun hs 1) 1
  have hs0 := congr_fun (congr_fun hs 0) 0; rw [hs1] at hs0; simpa using hs0.symm

/-- **Joint existence of faithful $\mathrm{PGL}_2(\mathbb{C})$-actions for all three polyhedral
groups**: $A_4$, $S_4$, and $A_5$ all embed faithfully into $\mathrm{PGL}_2(\mathbb{C})$,
witnessing that all polyhedral irreducibility and Wedderburn theorems in this module are
non-vacuous on all three groups simultaneously. -/
theorem exists_faithful_pgl2_polyhedral :
    (∃ φ₄ : alternatingGroup (Fin 4) →* PGL(2, ℂ), Function.Injective φ₄) ∧
    (∃ ψ₄ : Equiv.Perm (Fin 4) →* PGL(2, ℂ), Function.Injective ψ₄) ∧
    (∃ φ₅ : alternatingGroup (Fin 5) →* PGL(2, ℂ), Function.Injective φ₅) := by
  have hI1 : (Complex.I : ℂ) ≠ 1 := fun h ↦ by simpa using congrArg Complex.im h
  have hI2 : (Complex.I : ℂ) ^ 2 ≠ 1 := by rw [Complex.I_sq]; norm_num
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  obtain ⟨f₄, hf₄⟩ := exists_triangle_pgl2_hom Complex.I_ne_zero hI1 hI4
  let ψ₄ : Equiv.Perm (Fin 4) →* PGL(2, ℂ) :=
    f₄.comp TauCeti.TriangleGroup.equivOctahedral.symm.toMonoidHom
  have hψ₄_z2 : ψ₄ (([0, 1, 3, 2] : List (Fin 4)).formPerm ^ 2) ≠ 1 := by
    have hz_img : TauCeti.TriangleGroup.equivOctahedral (TauCeti.TriangleGroup.z 2 3 4) =
        ([0, 1, 3, 2] : List (Fin 4)).formPerm := by
      rw [TauCeti.TriangleGroup.equivOctahedral_apply, TauCeti.TriangleGroup.octahedralRep_z]
    have hsymm : ψ₄ (([0, 1, 3, 2] : List (Fin 4)).formPerm ^ 2) =
        f₄ (TauCeti.TriangleGroup.z 2 3 4 ^ 2) := by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_pow, ← hz_img,
        MulEquiv.symm_apply_apply]
    rw [hsymm]
    exact hf₄ 2 hI2
  have hψ₄_inj : Function.Injective ψ₄ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro σ hσ; by_contra hσ1
    have hnorm4 : ψ₄.ker.Normal := inferInstance
    let K : Subgroup (alternatingGroup (Fin 4)) := ψ₄.ker.comap (alternatingGroup (Fin 4)).subtype
    have hK_ne_bot : ∃ x : alternatingGroup (Fin 4), x ∈ K ∧ x ≠ 1 := by
      by_cases h_even : σ ∈ alternatingGroup (Fin 4)
      · exact ⟨⟨σ, h_even⟩, hσ, fun h ↦ hσ1 (congrArg Subtype.val h)⟩
      · have hnotcomm : ∃ τ : alternatingGroup (Fin 4), σ * τ.1 * σ⁻¹ * τ.1⁻¹ ≠ 1 := by
          by_contra hall; push Not at hall
          have h1 := hall ⟨([0, 1, 2] : List (Fin 4)).formPerm,
            Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
          have h2 := hall ⟨([0, 1, 3] : List (Fin 4)).formPerm,
            Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
          exact hσ1 (perm4_eq_one_of_comm_threeCycles σ h1 h2)
        obtain ⟨τ, hτ⟩ := hnotcomm
        let c : Equiv.Perm (Fin 4) := σ * τ.1 * σ⁻¹ * τ.1⁻¹
        have hc_even : c ∈ alternatingGroup (Fin 4) := by
          rw [Equiv.Perm.mem_alternatingGroup]
          simp [c, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp τ.2]
        have hc_ker : c ∈ ψ₄.ker := by
          simpa [c, mul_assoc] using ψ₄.ker.mul_mem hσ
            (hnorm4.conj_mem σ⁻¹ (ψ₄.ker.inv_mem hσ) τ.1)
        exact ⟨⟨c, hc_even⟩, hc_ker, fun h ↦ hτ (congrArg Subtype.val h)⟩
    obtain ⟨x, hxK, hx1⟩ := hK_ne_bot
    obtain ⟨g₁, g₂, hg₁₂⟩ := perm4_even_conj_prod_eq_z2 x.1
      (Equiv.Perm.mem_alternatingGroup.mp x.2) (fun h ↦ hx1 (Subtype.ext h))
    exact hψ₄_z2 (hg₁₂ ▸ ψ₄.ker.mul_mem
      (hnorm4.conj_mem x.1 hxK g₁) (hnorm4.conj_mem x.1 hxK g₂))
  have hζ₅_prim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 5)) 5 :=
    Complex.isPrimitiveRoot_exp 5 (by omega)
  obtain ⟨f₅, hf₅⟩ := exists_triangle_pgl2_hom (hζ₅_prim.ne_zero (by omega))
    (hζ₅_prim.ne_one (by omega)) hζ₅_prim.pow_eq_one
  let φ₅ : alternatingGroup (Fin 5) →* PGL(2, ℂ) :=
    f₅.comp TauCeti.TriangleGroup.equivIcosahedral.symm.toMonoidHom
  have hφ₅_inj : Function.Injective φ₅ := by
    have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
      alternatingGroup.isSimpleGroup (by simp)
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases hsimple.eq_bot_or_eq_top_of_normal φ₅.ker with hbot | htop
    · exact hbot
    · exfalso
      let z₅ := TauCeti.TriangleGroup.equivIcosahedral (TauCeti.TriangleGroup.z 2 3 5)
      have hz₅_ker : z₅ ∈ φ₅.ker := htop ▸ Subgroup.mem_top z₅
      have hfz1 : f₅ (TauCeti.TriangleGroup.z 2 3 5 ^ 1) = 1 := by
        rw [pow_one]
        have hz_eq : φ₅ z₅ = f₅ (TauCeti.TriangleGroup.z 2 3 5) := by
          simp [φ₅, z₅]
        exact hz_eq.symm.trans hz₅_ker
      exact hf₅ 1 (by rw [pow_one]; exact hζ₅_prim.ne_one (by omega)) hfz1
  exact ⟨⟨ψ₄.comp (alternatingGroup (Fin 4)).subtype, hψ₄_inj.comp Subtype.val_injective⟩,
    ⟨ψ₄, hψ₄_inj⟩, ⟨φ₅, hφ₅_inj⟩⟩

end PolyhedralWitnesses

end Papers.arxiv_2402_13986
