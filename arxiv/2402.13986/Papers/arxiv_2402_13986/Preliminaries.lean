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

public import PaperLib.Algebra.PolynomialIdentity.GroupAction.Basic
public import PaperLib.Algebra.PolynomialIdentity.GroupAction.Duality
public import Papers.arxiv_2402_13986.PGL2Actions
public import Papers.arxiv_2402_13986.Z2Graded

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Preliminaries on Group Actions, Relatively Free Pairs, and Duality

This module formalizes the Introduction (lines 74–75) and Section 1 (Preliminaries, lines 79–135)
of Códamo and Koshlukov (`arXiv:2402.13986v1`) for the associative-Lie pair
$(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$:

1. **Faithful quotient reduction**: `isGInvariantLieSubalgebra_sl2_pglConjHom`,
   `quotientActionHom`, `quotientEpimorphism`, and ideal descent
   `mem_weakGTIdeal_sl2_iff_map_quotient` / `mem_gTIdeal_sl2_iff_map_quotient`.
2. **Generic traceless matrices and relatively free pair $(R^G, S^G)$**: `genericSl2Mat`,
   `pglGenericConjHom`, `genericSl2Aut`, `relFreeAssocSubalg`, `relFreeLieSubalg`, and the
   universal property `liftG_genericSl2Mat_eq_zero_iff_mem_weakGTIdeal`.
3. **Conjugation invariance (`\label{mudar}`)**: `weakGTIdeal_pglConjHom_eq_of_conj` and
   `weakGTIdeal_pglConjHom_eq_of_isUnit_conj`.
4. **Berele's $\mathbb{Z}_2$-action example (`\label{exemploBerele}`)**: `bereleDiagMatrix`,
   `z2BereleAction`, `z2SignCharComplex`, and identification of `Algebra.charGrading` with
   `natZ2Grading ℂ`.
5. **Action–grading duality (`\label{Dualidade1}`, `\label{acao_graduacao}`, `\label{Dualidade2}`,
   `\label{Dualidade2_fraca}`)**: sharp $\mathbb{C}$-specializations of `GroupAction.Duality`
   (including `freeGAlgebra_existsUnique_gradedAlgHom`, `freeGAlgebra_freePair_isHomogeneous`,
   `isHomogeneous_lieSubalgebra_charGrading_iff_complex`, and
   `freeGPair_existsUnique_gradedPairHom`), together with the literal counterexamples
   `dualidade1_some_chi_counterexample` and `dualidade1_charGrading_some_g_counterexample` to the
   "some $\chi$" phrasing in `\label{Dualidade1}`.
6. **Natural $\mathbb{Z}_2$-graded basis (`\label{Prop}`)**: `sl2WeakZ2GradedIdeal_eq_span_complex`.

## Source correspondence

- Introduction (lines 74–75) and Section 1 (Lemma 1, Berele's $\mathbb{Z}_2$-action example,
  Theorem 2, Lemma 3, Proposition 4, Proposition 5, Proposition 6), `main.tex`
  (`arXiv:2402.13986v1`).
-/

public section

open scoped DirectSum MatrixGroups

namespace Papers.arxiv_2402_13986

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Faithful Quotient Reduction (Introduction, lines 74–75) -/

section QuotientReduction

/-- For every monoid homomorphism $\varphi : G \to \mathrm{PGL}_2(\mathbb{C})$, the traceless Lie
subalgebra $\mathfrak{sl}_2(\mathbb{C})$ is $G$-invariant under `pglConjHom.comp φ`. -/
theorem isGInvariantLieSubalgebra_sl2_pglConjHom {G : Type*} [Monoid G]
    (φ : G →* PGL(2, ℂ)) :
    Algebra.IsGInvariantLieSubalgebra (pglConjHom.comp φ)
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
  fun g _ hX ↦ mem_sl2_pglConjHom (φ g) hX

/-- The induced faithful projective action $\overline{G} = G / \ker \varphi \to
\mathrm{PGL}_2(\mathbb{C})$. -/
@[expose] noncomputable def quotientActionHom {G : Type*} [Group G] (φ : G →* PGL(2, ℂ)) :
    (G ⧸ φ.ker) →* PGL(2, ℂ) :=
  QuotientGroup.kerLift φ

/-- Definitional characterization of `quotientActionHom`. -/
theorem quotientActionHom_def {G : Type*} [Group G] (φ : G →* PGL(2, ℂ)) :
    quotientActionHom φ = QuotientGroup.kerLift φ := rfl

@[simp, grind =]
theorem quotientActionHom_mk {G : Type*} [Group G] (φ : G →* PGL(2, ℂ)) (g : G) :
    quotientActionHom φ (g : G ⧸ φ.ker) = φ g :=
  QuotientGroup.kerLift_mk φ g

/-- The quotient action `quotientActionHom φ` is injective (faithful). -/
theorem quotientActionHom_injective {G : Type*} [Group G] (φ : G →* PGL(2, ℂ)) :
    Function.Injective (quotientActionHom φ) :=
  QuotientGroup.kerLift_injective φ

/-- The canonical projection $\gamma : \mathbb{C}\langle X; G\rangle \to
\mathbb{C}\langle X; G / \ker \varphi\rangle$ sending $x^g$ to $x^{g \ker \varphi}$. -/
@[expose] def quotientEpimorphism (X : Type*) {G : Type*} [Group G] (φ : G →* PGL(2, ℂ)) :
    FreeAlgebra ℂ (X × G) →ₐ[ℂ] FreeAlgebra ℂ (X × (G ⧸ φ.ker)) :=
  FreeAlgebra.rename (fun p : X × G ↦ (p.1, (p.2 : G ⧸ φ.ker)))

/-- Definitional characterization of `quotientEpimorphism`. -/
theorem quotientEpimorphism_def (X : Type*) {G : Type*} [Group G] (φ : G →* PGL(2, ℂ)) :
    quotientEpimorphism X φ = FreeAlgebra.rename (fun p : X × G ↦ (p.1, (p.2 : G ⧸ φ.ker))) :=
  rfl

@[simp, grind =]
theorem quotientEpimorphism_ι {X G : Type*} [Group G] (φ : G →* PGL(2, ℂ)) (x : X) (g : G) :
    quotientEpimorphism X φ (FreeAlgebra.ι ℂ (x, g)) = FreeAlgebra.ι ℂ (x, (g : G ⧸ φ.ker)) := by
  rw [quotientEpimorphism_def, FreeAlgebra.rename_ι]

/-- `quotientEpimorphism X φ` is surjective. -/
theorem quotientEpimorphism_surjective (X : Type*) {G : Type*} [Group G]
    (φ : G →* PGL(2, ℂ)) :
    Function.Surjective (quotientEpimorphism X φ) :=
  Algebra.rename_quotientGroupMk_surjective φ.ker

/-- `quotientEpimorphism X φ` is $G$-equivariant. -/
theorem quotientEpimorphism_groupActionHom {X G : Type*} [Group G] (φ : G →* PGL(2, ℂ))
    (g : G) (f : FreeAlgebra ℂ (X × G)) :
    quotientEpimorphism X φ (FreeAlgebra.groupActionHom ℂ X G g f) =
      FreeAlgebra.groupActionHom ℂ X (G ⧸ φ.ker) (g : G ⧸ φ.ker) (quotientEpimorphism X φ f) :=
  Algebra.rename_quotientGroupMk_groupActionHom φ.ker g f

private theorem pglConjHom_comp_quotientActionHom_eq {G : Type*} [Group G]
    (φ : G →* PGL(2, ℂ)) :
    have hH : φ.ker ≤ (pglConjHom.comp φ).ker := fun g hg ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]
    pglConjHom.comp (quotientActionHom φ) =
      QuotientGroup.lift φ.ker (pglConjHom.comp φ) hH := by
  intro hH
  refine MonoidHom.ext fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H g =>
  rw [MonoidHom.comp_apply, quotientActionHom_mk, QuotientGroup.lift_mk, MonoidHom.comp_apply]

/-- Descent of weak $G$-identities of $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$ to the
faithful quotient $G / \ker \varphi$. -/
theorem mem_weakGTIdeal_sl2_iff_map_quotient {X G : Type*} [Group G] (φ : G →* PGL(2, ℂ))
    (f : FreeAlgebra ℂ (X × G)) :
    f ∈ Algebra.weakGTIdeal ℂ X (pglConjHom.comp φ) (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) ↔
      quotientEpimorphism X φ f ∈
        Algebra.weakGTIdeal ℂ X (pglConjHom.comp (quotientActionHom φ))
          (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  have hH : φ.ker ≤ (pglConjHom.comp φ).ker := fun g hg ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]
  rw [pglConjHom_comp_quotientActionHom_eq φ, quotientEpimorphism_def]
  exact Algebra.mem_weakGTIdeal_iff_map_quotient φ.ker hH _ f

/-- Descent of ordinary $G$-identities of $M_2(\mathbb{C})$ to the faithful quotient
$G / \ker \varphi$. -/
theorem mem_gTIdeal_sl2_iff_map_quotient {X G : Type*} [Group G] (φ : G →* PGL(2, ℂ))
    (f : FreeAlgebra ℂ (X × G)) :
    f ∈ Algebra.gTIdeal ℂ X (pglConjHom.comp φ) ↔
      quotientEpimorphism X φ f ∈
        Algebra.gTIdeal ℂ X (pglConjHom.comp (quotientActionHom φ)) := by
  have hH : φ.ker ≤ (pglConjHom.comp φ).ker := fun g hg ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]
  rw [pglConjHom_comp_quotientActionHom_eq φ, quotientEpimorphism_def]
  exact Algebra.mem_gTIdeal_iff_map_quotient φ.ker hH f

end QuotientReduction

/-! ### 2. Generic Traceless Matrices and Relatively Free Pair $(R^G, S^G)$ (Lines 79–83) -/

section RelativelyFreePair

/-- Generic traceless matrix
$s_i = \begin{pmatrix} a_i & b_i \\ c_i & -a_i \end{pmatrix}$ over
`MvPolynomial (Fin 3 × ℕ) ℂ` with $a_i = X_{(0, i)}$, $b_i = X_{(1, i)}$, $c_i = X_{(2, i)}$. -/
@[expose] noncomputable def genericSl2Mat (i : ℕ) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) :=
  Matrix.of ![![MvPolynomial.X (0, i), MvPolynomial.X (1, i)],
    ![MvPolynomial.X (2, i), -MvPolynomial.X (0, i)]]

/-- Definitional formula for `genericSl2Mat`. -/
theorem genericSl2Mat_def (i : ℕ) :
    genericSl2Mat i =
      Matrix.of ![![MvPolynomial.X (0, i), MvPolynomial.X (1, i)],
        ![MvPolynomial.X (2, i), -MvPolynomial.X (0, i)]] := rfl

@[simp, grind =]
theorem genericSl2Mat_apply (i : ℕ) (r s : Fin 2) :
    genericSl2Mat i r s =
      ![![MvPolynomial.X (0, i), MvPolynomial.X (1, i)],
        ![MvPolynomial.X (2, i), -MvPolynomial.X (0, i)]] r s := rfl

/-- Every generic matrix `genericSl2Mat i` lies in
`LieAlgebra.SpecialLinear.sl (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)`. -/
theorem genericSl2Mat_mem_sl (i : ℕ) :
    genericSl2Mat i ∈ LieAlgebra.SpecialLinear.sl (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) := by
  rw [mem_sl2_iff]
  simp

private noncomputable abbrev matC :
    Matrix (Fin 2) (Fin 2) ℂ →+* Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) :=
  (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3 × ℕ) ℂ).mapMatrix

private lemma matC_mul_inv (B : GL (Fin 2) ℂ) :
    matC (B : Matrix (Fin 2) (Fin 2) ℂ) * matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

private lemma matC_inv_mul (B : GL (Fin 2) ℂ) :
    matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * matC (B : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]

private noncomputable def gl2GenericConjAlgHom (B : GL (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) →ₐ[ℂ]
      Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) where
  toFun X :=
    matC (B : Matrix (Fin 2) (Fin 2) ℂ) * X * matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)
  map_one' := by
    rw [Matrix.mul_one, matC_mul_inv]
  map_mul' X Y := by
    have hinv := matC_inv_mul B
    calc matC (B : Matrix (Fin 2) (Fin 2) ℂ) * (X * Y) *
          matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)
        = (matC (B : Matrix (Fin 2) (Fin 2) ℂ) * X) *
            (matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * matC (B : Matrix (Fin 2) (Fin 2) ℂ)) *
            (Y * matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) := by
              rw [hinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (matC (B : Matrix (Fin 2) (Fin 2) ℂ) * X * matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) *
            (matC (B : Matrix (Fin 2) (Fin 2) ℂ) * Y *
              matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) := by
              simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    have halg :
        algebraMap ℂ (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)) c =
          matC (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) c) := by
      refine Matrix.ext fun r s ↦ ?_
      by_cases h : r = s <;> simp [Matrix.algebraMap_eq_diagonal, h]
    rw [halg, ← map_mul, ← Algebra.commutes c (B : Matrix (Fin 2) (Fin 2) ℂ),
      map_mul, Matrix.mul_assoc, matC_mul_inv, Matrix.mul_one]

private noncomputable def gl2GenericConjAut :
    GL (Fin 2) ℂ →*
      (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) ≃ₐ[ℂ]
        Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)) where
  toFun B :=
    AlgEquiv.ofAlgHom (gl2GenericConjAlgHom B) (gl2GenericConjAlgHom B⁻¹)
      (by
        ext X : 1
        simp only [AlgHom.comp_apply, AlgHom.id_apply, gl2GenericConjAlgHom, AlgHom.coe_mk,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv]
        have h1 := matC_mul_inv B
        calc matC (B : Matrix (Fin 2) (Fin 2) ℂ) *
              (matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * X *
                matC (B : Matrix (Fin 2) (Fin 2) ℂ)) *
              matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)
            = (matC (B : Matrix (Fin 2) (Fin 2) ℂ) *
                matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) * X *
              (matC (B : Matrix (Fin 2) (Fin 2) ℂ) *
                matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [h1, Matrix.one_mul, Matrix.mul_one])
      (by
        ext X : 1
        simp only [AlgHom.comp_apply, AlgHom.id_apply, gl2GenericConjAlgHom, AlgHom.coe_mk,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv]
        have h1 := matC_inv_mul B
        calc matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *
              (matC (B : Matrix (Fin 2) (Fin 2) ℂ) * X *
                matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) *
              matC (B : Matrix (Fin 2) (Fin 2) ℂ)
            = (matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *
                matC (B : Matrix (Fin 2) (Fin 2) ℂ)) * X *
              (matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *
                matC (B : Matrix (Fin 2) (Fin 2) ℂ)) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [h1, Matrix.one_mul, Matrix.mul_one])
  map_one' := by
    apply AlgEquiv.ext; intro X
    change matC ((1 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * X *
        matC (↑(1 : GL (Fin 2) ℂ)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = X
    rw [inv_one, Units.val_one, map_one, Matrix.one_mul, Matrix.mul_one]
  map_mul' B₁ B₂ := by
    apply AlgEquiv.ext; intro X
    change matC ((B₁ * B₂ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * X *
        matC (↑(B₁ * B₂)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) =
      matC (B₁ : Matrix (Fin 2) (Fin 2) ℂ) *
        (matC (B₂ : Matrix (Fin 2) (Fin 2) ℂ) * X * matC (↑B₂⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) *
        matC (↑B₁⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)
    rw [Units.val_mul, _root_.mul_inv_rev, Units.val_mul, map_mul, map_mul]
    simp only [Matrix.mul_assoc]

private lemma gl2GenericConjAut_comp_scalar :
    gl2GenericConjAut.comp (GeneralLinearGroup.scalar (Fin 2)) = 1 := by
  apply MonoidHom.ext; intro u
  apply AlgEquiv.ext; intro X
  refine Matrix.ext fun r s ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.one_apply, AlgEquiv.one_apply]
  have happly : gl2GenericConjAut (GeneralLinearGroup.scalar (Fin 2) u) X =
      matC (Matrix.scalar (Fin 2) (u : ℂ)) * X *
        matC (Matrix.scalar (Fin 2) ((u⁻¹ : ℂˣ) : ℂ)) := by
    change matC ((GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) * X *
      matC (↑(GeneralLinearGroup.scalar (Fin 2) u)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [← map_inv]; rfl
  rw [happly]
  have hL : matC (Matrix.scalar (Fin 2) (u : ℂ)) =
      Matrix.diagonal (fun _ ↦ MvPolynomial.C (u : ℂ)) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [hij, scalar_apply]
  have hR : matC (Matrix.scalar (Fin 2) ((u⁻¹ : ℂˣ) : ℂ)) =
      Matrix.diagonal (fun _ ↦ MvPolynomial.C ((u⁻¹ : ℂˣ) : ℂ)) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [hij, scalar_apply]
  rw [hL, hR, mul_diagonal, diagonal_mul]
  simp only [mul_comm (MvPolynomial.C (u : ℂ)) (X r s), mul_assoc,
    ← map_mul, Units.mul_inv, map_one, mul_one]

/-- The projective conjugation action of $\mathrm{PGL}_2(\mathbb{C})$ on
$M_2(\mathbb{C}[a_i, b_i, c_i])$. -/
noncomputable def pglGenericConjHom :
    PGL(2, ℂ) →*
      (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) ≃ₐ[ℂ]
        Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)) :=
  ProjGenLinGroup.lift gl2GenericConjAut gl2GenericConjAut_comp_scalar

@[simp, grind =]
theorem pglGenericConjHom_mk_apply (B : GL (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)) :
    pglGenericConjHom (ProjGenLinGroup.mk B) X =
      (B : Matrix (Fin 2) (Fin 2) ℂ).map MvPolynomial.C * X *
        (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ).map MvPolynomial.C := by
  rw [pglGenericConjHom, ProjGenLinGroup.lift_mk]; rfl

/-- On constant matrices mapped via `MvPolynomial.C`, `pglGenericConjHom` reduces entrywise to
`gl2ConjAut`. -/
theorem pglGenericConjHom_map_C (B : GL (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pglGenericConjHom (ProjGenLinGroup.mk B) (X.map MvPolynomial.C) =
      (gl2ConjAut B X).map MvPolynomial.C := by
  rw [pglGenericConjHom_mk_apply, gl2ConjAut_apply]
  change matC (B : Matrix (Fin 2) (Fin 2) ℂ) * matC X *
      matC (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) =
    matC ((B : Matrix (Fin 2) (Fin 2) ℂ) * X * (↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ))
  rw [← map_mul, ← map_mul]

/-- The $G$-action on $M_2(\mathbb{C}[a_i, b_i, c_i])$ induced by $\varphi : G \to
\mathrm{PGL}_2(\mathbb{C})$. -/
@[expose] noncomputable def genericSl2Aut {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ)) :
    G →*
      (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) ≃ₐ[ℂ]
        Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)) :=
  pglGenericConjHom.comp φ

/-- Definitional formula for `genericSl2Aut`. -/
theorem genericSl2Aut_def {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ)) :
    genericSl2Aut φ = pglGenericConjHom.comp φ := rfl

@[simp, grind =]
theorem genericSl2Aut_apply {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ)) (g : G)
    (X : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)) :
    genericSl2Aut φ g X = pglGenericConjHom (φ g) X := rfl

/-- Conjugation by `genericSl2Aut φ g` preserves tracelessness. -/
theorem genericSl2Aut_mem_sl {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ)) (g : G)
    {X : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)}
    (hX : X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)) :
    genericSl2Aut φ g X ∈
      LieAlgebra.SpecialLinear.sl (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) := by
  rw [genericSl2Aut_apply]
  induction φ g using ProjGenLinGroup.induction_on with | mk B =>
  rw [LieAlgebra.SpecialLinear.mem_sl_iff] at hX ⊢
  rw [pglGenericConjHom_mk_apply, Matrix.trace_mul_cycle]
  rw [show ((↑B⁻¹ : Matrix (Fin 2) (Fin 2) ℂ).map MvPolynomial.C) *
      ((B : Matrix (Fin 2) (Fin 2) ℂ).map MvPolynomial.C) = 1 from matC_inv_mul B,
    Matrix.one_mul, hX]

/-- The relatively free associative $G$-algebra $R^G \subseteq M_2(\mathbb{C}[a_i, b_i, c_i])$
generated over $\mathbb{C}$ by the $G$-orbit of the generic traceless matrices `genericSl2Mat i`.
-/
@[expose] noncomputable def relFreeAssocSubalg {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ)) :
    Subalgebra ℂ (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)) :=
  Algebra.adjoin ℂ {M | ∃ (g : G) (i : ℕ), M = genericSl2Aut φ g (genericSl2Mat i)}

/-- Definitional formula for `relFreeAssocSubalg`. -/
theorem relFreeAssocSubalg_def {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ)) :
    relFreeAssocSubalg φ =
      Algebra.adjoin ℂ {M | ∃ (g : G) (i : ℕ), M = genericSl2Aut φ g (genericSl2Mat i)} := rfl

/-- The relatively free Lie $G$-algebra $S^G \subseteq M_2(\mathbb{C}[a_i, b_i, c_i])$
generated over $\mathbb{C}$ by the $G$-orbit of the generic traceless matrices `genericSl2Mat i`.
-/
@[expose] noncomputable def relFreeLieSubalg {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ)) :
    LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)) :=
  LieSubalgebra.lieSpan ℂ (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ))
    {M | ∃ (g : G) (i : ℕ), M = genericSl2Aut φ g (genericSl2Mat i)}

/-- Definitional formula for `relFreeLieSubalg`. -/
theorem relFreeLieSubalg_def {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ)) :
    relFreeLieSubalg φ =
      LieSubalgebra.lieSpan ℂ (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ))
        {M | ∃ (g : G) (i : ℕ), M = genericSl2Aut φ g (genericSl2Mat i)} := rfl

/-- Every element of $S^G$ is traceless. -/
theorem relFreeLieSubalg_mem_sl2 {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ))
    {M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)} (hM : M ∈ relFreeLieSubalg φ) :
    M ∈ LieAlgebra.SpecialLinear.sl (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) := by
  rw [relFreeLieSubalg_def] at hM
  induction hM using LieSubalgebra.lieSpan_induction with
  | mem _ hu =>
    rcases hu with ⟨g, i, rfl⟩
    exact genericSl2Aut_mem_sl φ g (genericSl2Mat_mem_sl i)
  | zero => exact LieSubalgebra.zero_mem _
  | add _ _ _ _ ha hb => exact LieSubalgebra.add_mem _ ha hb
  | smul r _ _ ha =>
    rw [LieAlgebra.SpecialLinear.mem_sl_iff] at ha ⊢
    simp [Matrix.trace_smul, ha]
  | lie _ _ _ _ ha hb => exact LieSubalgebra.lie_mem _ ha hb

/-- $S^G$ is $G$-invariant under `genericSl2Aut φ`. -/
theorem isGInvariantLieSubalgebra_relFreeLieSubalg {G : Type*} [Monoid G]
    (φ : G →* PGL(2, ℂ)) :
    Algebra.IsGInvariantLieSubalgebra (genericSl2Aut φ) (relFreeLieSubalg φ) := by
  intro h M hM
  rw [relFreeLieSubalg_def] at hM ⊢
  induction hM using LieSubalgebra.lieSpan_induction with
  | mem _ hu =>
    rcases hu with ⟨g, i, rfl⟩
    rw [← AlgEquiv.mul_apply, ← map_mul]
    exact LieSubalgebra.subset_lieSpan ⟨h * g, i, rfl⟩
  | zero => rw [map_zero]; exact LieSubalgebra.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact LieSubalgebra.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact LieSubalgebra.smul_mem _ r ha
  | lie a b _ _ ha hb =>
    change genericSl2Aut φ h (a * b - b * a) ∈ _
    rw [map_sub, map_mul, map_mul]
    exact LieSubalgebra.lie_mem _ ha hb

/-- $R^G$ equals the image of `FreeAlgebra.liftG ℂ (genericSl2Aut φ) genericSl2Mat`. -/
theorem relFreeAssocSubalg_eq_range_liftG {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ)) :
    relFreeAssocSubalg φ = (FreeAlgebra.liftG ℂ (genericSl2Aut φ) genericSl2Mat).range := by
  refine le_antisymm ?_ ?_
  · rw [relFreeAssocSubalg_def, Algebra.adjoin_le_iff]
    rintro _ ⟨g, i, rfl⟩
    exact ⟨FreeAlgebra.ι ℂ (i, g), FreeAlgebra.liftG_ι _ _ i g⟩
  · rintro _ ⟨f, rfl⟩
    change FreeAlgebra.liftG ℂ (genericSl2Aut φ) genericSl2Mat f ∈ relFreeAssocSubalg φ
    induction f using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes]
      exact (relFreeAssocSubalg φ).algebraMap_mem r
    | grade1 p =>
      rw [FreeAlgebra.liftG_ι, relFreeAssocSubalg_def]
      exact Algebra.subset_adjoin ⟨p.2, p.1, rfl⟩
    | mul a b ha hb => rw [map_mul]; exact (relFreeAssocSubalg φ).mul_mem ha hb
    | add a b ha hb => rw [map_add]; exact (relFreeAssocSubalg φ).add_mem ha hb

/-- $S^G$ equals the image of `FreeAlgebra.freeLieGSubalgebra ℂ ℕ G` under
`FreeAlgebra.liftG ℂ (genericSl2Aut φ) genericSl2Mat`. -/
theorem relFreeLieSubalg_eq_map_freeLieGSubalgebra {G : Type*} [Monoid G]
    (φ : G →* PGL(2, ℂ)) :
    relFreeLieSubalg φ =
      (FreeAlgebra.freeLieGSubalgebra ℂ ℕ G).map
        (FreeAlgebra.liftG ℂ (genericSl2Aut φ) genericSl2Mat).toLieHom := by
  refine le_antisymm ?_ ?_
  · rw [relFreeLieSubalg_def, LieSubalgebra.lieSpan_le]
    rintro _ ⟨g, i, rfl⟩
    exact ⟨FreeAlgebra.ι ℂ (i, g), FreeAlgebra.ι_mem_freeLieGSubalgebra (i, g),
      FreeAlgebra.liftG_ι _ _ i g⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [FreeAlgebra.freeLieGSubalgebra_def] at hu
    change FreeAlgebra.liftG ℂ (genericSl2Aut φ) genericSl2Mat u ∈ relFreeLieSubalg φ
    induction hu using LieSubalgebra.lieSpan_induction with
    | mem _ hp =>
      rcases hp with ⟨⟨i, g⟩, rfl⟩
      rw [FreeAlgebra.liftG_ι, relFreeLieSubalg_def]
      exact LieSubalgebra.subset_lieSpan ⟨g, i, rfl⟩
    | zero => rw [map_zero]; exact (relFreeLieSubalg φ).zero_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact (relFreeLieSubalg φ).add_mem ha hb
    | smul r _ _ ha => rw [map_smul]; exact (relFreeLieSubalg φ).smul_mem r ha
    | lie a b _ _ ha hb =>
      change FreeAlgebra.liftG ℂ (genericSl2Aut φ) genericSl2Mat (a * b - b * a) ∈ _
      rw [map_sub, map_mul, map_mul]
      exact (relFreeLieSubalg φ).lie_mem ha hb

private noncomputable def aevalMat (x : Fin 3 × ℕ → ℂ) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toRingHom := (MvPolynomial.aeval x).toRingHom.mapMatrix
  commutes' c := by
    refine Matrix.ext fun r s ↦ ?_
    by_cases h : r = s <;> simp [Matrix.algebraMap_eq_diagonal, h]

private lemma aevalMat_genericSl2Aut {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ))
    (x : Fin 3 × ℕ → ℂ) (g : G) (M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 × ℕ) ℂ)) :
    aevalMat x (genericSl2Aut φ g M) = (pglConjHom.comp φ) g (aevalMat x M) := by
  rw [genericSl2Aut_apply, MonoidHom.comp_apply]
  induction φ g using ProjGenLinGroup.induction_on with | mk B =>
  rw [pglGenericConjHom_mk_apply, pglConjHom_mk_apply]
  ext r s
  simp [aevalMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma aevalMat_comp_liftG {G : Type*} [Monoid G] (φ : G →* PGL(2, ℂ))
    (x : Fin 3 × ℕ → ℂ) :
    (aevalMat x).comp (FreeAlgebra.liftG ℂ (genericSl2Aut φ) genericSl2Mat) =
      FreeAlgebra.liftG ℂ (pglConjHom.comp φ) (fun i ↦ aevalMat x (genericSl2Mat i)) := by
  apply FreeAlgebra.hom_ext; funext ⟨i, g⟩
  simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.liftG_ι]
  exact aevalMat_genericSl2Aut φ x g (genericSl2Mat i)

/-- **Universal property of generic traceless matrices**: a $G$-polynomial `f` vanishes on
`genericSl2Mat` under `genericSl2Aut φ` if and only if it is a weak $G$-identity of
$(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$. -/
theorem liftG_genericSl2Mat_eq_zero_iff_mem_weakGTIdeal {G : Type*} [Monoid G]
    (φ : G →* PGL(2, ℂ)) (f : FreeAlgebra ℂ (ℕ × G)) :
    FreeAlgebra.liftG ℂ (genericSl2Aut φ) genericSl2Mat f = 0 ↔
      f ∈ Algebra.weakGTIdeal ℂ ℕ (pglConjHom.comp φ)
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  rw [Algebra.mem_weakGTIdeal_iff, Algebra.satisfiesWeakGPoly_def]
  constructor
  · intro hf v hv
    let x : Fin 3 × ℕ → ℂ := fun p ↦
      if p.1 = 0 then v p.2 0 0 else if p.1 = 1 then v p.2 0 1 else v p.2 1 0
    have hv_eq : (fun i ↦ aevalMat x (genericSl2Mat i)) = v := by
      funext i
      have htr : v i 1 1 = -v i 0 0 := eq_neg_of_add_eq_zero_right (mem_sl2_iff.mp (hv i))
      ext r s
      fin_cases r <;> fin_cases s <;> simp [aevalMat, x, htr]
    have h0 := congrArg (aevalMat x) hf
    rw [map_zero, ← AlgHom.comp_apply, aevalMat_comp_liftG, hv_eq] at h0
    exact h0
  · intro hf
    refine Matrix.ext fun r s ↦ ?_
    apply MvPolynomial.funext; intro x
    have hsl : ∀ i, aevalMat x (genericSl2Mat i) ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := by
      intro i
      rw [mem_sl2_iff]
      simp [aevalMat]
    have h0 : aevalMat x (FreeAlgebra.liftG ℂ (genericSl2Aut φ) genericSl2Mat f) = 0 := by
      rw [← AlgHom.comp_apply, aevalMat_comp_liftG]
      exact hf _ hsl
    simpa [aevalMat] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M r s) h0

/-- The relatively free pair $(R^G, S^G)$ has the exact same weak $G$-identities as
$(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$. -/
theorem weakGTIdeal_relFreePair_eq {G : Type*} [Group G] (φ : G →* PGL(2, ℂ)) :
    Algebra.weakGTIdeal ℂ ℕ (genericSl2Aut φ) (relFreeLieSubalg φ) =
      Algebra.weakGTIdeal ℂ ℕ (pglConjHom.comp φ)
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  ext f
  rw [Algebra.mem_weakGTIdeal_iff, Algebra.satisfiesWeakGPoly_def]
  constructor
  · intro hf
    rw [← liftG_genericSl2Mat_eq_zero_iff_mem_weakGTIdeal]
    exact hf genericSl2Mat fun i ↦
      by rw [relFreeLieSubalg_def]; exact LieSubalgebra.subset_lieSpan ⟨1, i, by simp⟩
  · intro hf v hv
    have hex : ∀ i, ∃ w ∈ FreeAlgebra.freeLieGSubalgebra ℂ ℕ G,
        FreeAlgebra.liftG ℂ (genericSl2Aut φ) genericSl2Mat w = v i := by
      intro i
      have hvi := hv i
      rw [relFreeLieSubalg_eq_map_freeLieGSubalgebra] at hvi
      exact hvi
    choose w hw_mem hw_eq using hex
    let θ := FreeAlgebra.liftG ℂ (FreeAlgebra.groupActionHom ℂ ℕ G) w
    have hθ : FreeAlgebra.IsGPairEnd θ := FreeAlgebra.isGPairEnd_liftG hw_mem
    have hwf : θ f ∈
        Algebra.weakGTIdeal ℂ ℕ (pglConjHom.comp φ)
          (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
      Algebra.isWeakGTIdeal_weakGTIdeal (isGInvariantLieSubalgebra_sl2_pglConjHom φ) θ hθ f hf
    have hcomp : (FreeAlgebra.liftG ℂ (genericSl2Aut φ) genericSl2Mat).comp θ =
        FreeAlgebra.liftG ℂ (genericSl2Aut φ) v := by
      apply FreeAlgebra.hom_ext; funext ⟨i, g⟩
      simp only [AlgHom.comp_apply, Function.comp_apply, FreeAlgebra.liftG_ι, θ]
      rw [FreeAlgebra.liftG_groupActionHom, hw_eq i]
    have h0 := (liftG_genericSl2Mat_eq_zero_iff_mem_weakGTIdeal φ (θ f)).mpr hwf
    rwa [← AlgHom.comp_apply, hcomp] at h0

end RelativelyFreePair

/-! ### 3. Conjugation Invariance (`\label{mudar}`, lines 85–87) -/

section ConjugationInvariance

/-- If two actions $\varphi, \psi : G \to \mathrm{PGL}_2(\mathbb{C})$ satisfy
$\mathrm{mk}(B) \varphi(g) \mathrm{mk}(B)^{-1} = \psi(g)$ for all $g \in G$, then they induce the
same weak $G$-ideal on $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$. -/
theorem weakGTIdeal_pglConjHom_eq_of_conj {X G : Type*} [Monoid G]
    {φ ψ : G →* PGL(2, ℂ)} (B : GL (Fin 2) ℂ)
    (hconj : ∀ g : G, ProjGenLinGroup.mk B * φ g * (ProjGenLinGroup.mk B)⁻¹ = ψ g) :
    Algebra.weakGTIdeal ℂ X (pglConjHom.comp φ) (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) =
      Algebra.weakGTIdeal ℂ X (pglConjHom.comp ψ) (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  let u : PGL(2, ℂ) := (ProjGenLinGroup.mk B)⁻¹
  let e : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := pglConjHom u
  have he_symm : e.symm = pglConjHom u⁻¹ := by
    rw [← AlgEquiv.aut_inv, ← map_inv]
  refine Algebra.weakGTIdeal_eq_of_conj e (fun A ↦ ⟨fun hA ↦ ?_, mem_sl2_pglConjHom u⟩)
    (fun g A ↦ ?_)
  · have hmem := mem_sl2_pglConjHom u⁻¹ hA
    rwa [← he_symm, e.symm_apply_apply] at hmem
  · have hφg : φ g = u * ψ g * u⁻¹ := by
      rw [← hconj g]; simp [u, mul_assoc]
    calc (pglConjHom.comp φ) g A
        = pglConjHom (u * ψ g * u⁻¹) A := by rw [MonoidHom.comp_apply, hφg]
      _ = e (pglConjHom (ψ g) (e.symm A)) := by
          rw [map_mul, map_mul, he_symm]; rfl

/-- **Conjugation invariance (`\label{mudar}`)**: if $B \in M_2(\mathbb{C})$ is an invertible
matrix (`IsUnit B`) and $\varphi(g) = \mathrm{mk}(B) \psi(g) \mathrm{mk}(B)^{-1}$ for all
$g \in G$, then $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$ has the same weak $G$-identities
under $\varphi$ and $\psi$. -/
theorem weakGTIdeal_pglConjHom_eq_of_isUnit_conj {X G : Type*} [Monoid G]
    {φ ψ : G →* PGL(2, ℂ)} (B : Matrix (Fin 2) (Fin 2) ℂ) (hB : IsUnit B)
    (hconj : ∀ g : G,
      φ g = ProjGenLinGroup.mk hB.unit * ψ g * (ProjGenLinGroup.mk hB.unit)⁻¹) :
    Algebra.weakGTIdeal ℂ X (pglConjHom.comp φ) (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) =
      Algebra.weakGTIdeal ℂ X (pglConjHom.comp ψ) (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
  (weakGTIdeal_pglConjHom_eq_of_conj hB.unit (fun g ↦ (hconj g).symm)).symm

end ConjugationInvariance

/-! ### 4. Berele's $\mathbb{Z}_2$-Action Example (`\label{exemploBerele}`, lines 96–99) -/

section ExemploBerele

/-- The diagonal involution $B = e_{11} - e_{22} \in \mathrm{GL}_2(\mathbb{C})$. -/
@[expose] noncomputable def bereleDiagMatrix : GL (Fin 2) ℂ :=
  cyclicGenMatrix (-1) (by norm_num)

/-- Definitional formula for `bereleDiagMatrix`. -/
theorem bereleDiagMatrix_def :
    bereleDiagMatrix = cyclicGenMatrix (-1) (by norm_num) := rfl

@[simp, grind =]
theorem coe_bereleDiagMatrix :
    (bereleDiagMatrix : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![1, -1] := by
  rw [bereleDiagMatrix_def, coe_cyclicGenMatrix]

@[simp, grind =]
theorem bereleDiagMatrix_sq : bereleDiagMatrix * bereleDiagMatrix = 1 := by
  apply Units.ext
  rw [Units.val_mul, coe_bereleDiagMatrix, Units.val_one, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem bereleDiagMatrix_inv : bereleDiagMatrix⁻¹ = bereleDiagMatrix :=
  inv_eq_of_mul_eq_one_right bereleDiagMatrix_sq

private lemma z2_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  generalize hz : g.toAdd = z
  fin_cases z
  · exact Or.inl (Multiplicative.toAdd.injective (hz.trans toAdd_one.symm))
  · exact Or.inr (Multiplicative.toAdd.injective (hz.trans (toAdd_ofAdd 1).symm))

/-- The $\mathbb{Z}_2$-action on $M_2(\mathbb{C})$ from `\label{exemploBerele}`, sending the
nontrivial generator to conjugation by `bereleDiagMatrix` (`gl2ConjAut bereleDiagMatrix`). -/
@[expose] noncomputable def z2BereleAction :
    Multiplicative (ZMod 2) →* (Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) where
  toFun g := if g.toAdd = 0 then 1 else gl2ConjAut bereleDiagMatrix
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hsq : gl2ConjAut bereleDiagMatrix * gl2ConjAut bereleDiagMatrix = 1 := by
      rw [← map_mul, bereleDiagMatrix_sq, map_one]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases z2_cases g₁ with rfl | rfl <;> rcases z2_cases g₂ with rfl | rfl <;>
      simp [toAdd_mul, h11, h10, hsq]

/-- Definitional formula for `z2BereleAction`. -/
theorem z2BereleAction_def (g : Multiplicative (ZMod 2)) :
    z2BereleAction g = if g.toAdd = 0 then 1 else gl2ConjAut bereleDiagMatrix := rfl

@[simp, grind =]
theorem z2BereleAction_one : z2BereleAction 1 = 1 := map_one z2BereleAction

@[simp, grind =]
theorem z2BereleAction_ofAdd_one :
    z2BereleAction (Multiplicative.ofAdd (1 : ZMod 2)) = gl2ConjAut bereleDiagMatrix := by
  rw [z2BereleAction_def, toAdd_ofAdd, ite_eq_right (by decide)]

/-- Explicit matrix entries for the action of `Multiplicative.ofAdd 1` under `z2BereleAction`. -/
theorem z2BereleAction_ofAdd_one_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    z2BereleAction (Multiplicative.ofAdd (1 : ZMod 2)) X =
      Matrix.of ![![X 0 0, -X 0 1], ![-X 1 0, X 1 1]] := by
  rw [z2BereleAction_ofAdd_one, gl2ConjAut_apply, bereleDiagMatrix_inv, coe_bereleDiagMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The nontrivial sign character $\chi_2 : \mathbb{Z}_2 \to \mathbb{C}^\times$ sending the
generator to $-1$. -/
@[expose] def z2SignCharComplex : Multiplicative (ZMod 2) →* ℂˣ where
  toFun g := if g.toAdd = 0 then 1 else -1
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases z2_cases g₁ with rfl | rfl <;> rcases z2_cases g₂ with rfl | rfl <;>
      exact Units.ext (by simp [h11, h10])

/-- Definitional formula for `z2SignCharComplex`. -/
theorem z2SignCharComplex_def (g : Multiplicative (ZMod 2)) :
    z2SignCharComplex g = if g.toAdd = 0 then 1 else -1 := rfl

@[simp, grind =]
theorem coe_z2SignCharComplex_one : (z2SignCharComplex 1 : ℂ) = 1 := rfl

@[simp, grind =]
theorem coe_z2SignCharComplex_ofAdd_one :
    (z2SignCharComplex (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ) = -1 := by
  rw [z2SignCharComplex_def, toAdd_ofAdd, ite_eq_right (by decide)]; norm_num

private lemma z2_complex_char_cases (χ : Multiplicative (ZMod 2) →* ℂˣ) :
    χ = 1 ∨ χ = z2SignCharComplex := by
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hsq : (χ g₁ : ℂ) ^ 2 = 1 := by
    have hg₁ : g₁ * g₁ = 1 := by decide
    rw [sq, ← Units.val_mul, ← map_mul, hg₁, map_one, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact Or.inl <| MonoidHom.ext fun g ↦
      (z2_cases g).elim (fun h ↦ h ▸ χ.map_one) (fun h ↦ h ▸ Units.ext h1)
  · exact Or.inr <| MonoidHom.ext fun g ↦
      (z2_cases g).elim (fun h ↦ h ▸ χ.map_one)
        (fun h ↦ h ▸ Units.ext (hm1.trans coe_z2SignCharComplex_ofAdd_one.symm))

/-- In `\label{exemploBerele}`, the trivial-character eigenspace of `z2BereleAction` is the
diagonal (even) component `natZ2Grading ℂ z2Even`. -/
theorem charGrading_z2BereleAction_zero :
    Algebra.charGrading ℂ z2BereleAction 0 = natZ2Grading ℂ z2Even := by
  ext A
  rw [Algebra.mem_charGrading_iff, show z2Even = 0 from rfl, mem_natZ2Grading_zero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h01, h10⟩ g ↦ ?_⟩
  · have hg := h (Multiplicative.ofAdd (1 : ZMod 2))
    rw [z2BereleAction_ofAdd_one_apply, toMul_zero, MonoidHom.one_apply, Units.val_one,
      one_smul] at hg
    have h01 : -A 0 1 = A 0 1 := by simpa using congrFun (congrFun hg 0) 1
    have h10 : -A 1 0 = A 1 0 := by simpa using congrFun (congrFun hg 1) 0
    exact ⟨CharZero.eq_neg_self_iff.mp h01.symm, CharZero.eq_neg_self_iff.mp h10.symm⟩
  · rw [toMul_zero, MonoidHom.one_apply, Units.val_one, one_smul]
    rcases z2_cases g with rfl | rfl
    · rw [z2BereleAction_one, AlgEquiv.one_apply]
    · rw [z2BereleAction_ofAdd_one_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]

/-- In `\label{exemploBerele}`, the sign-character eigenspace of `z2BereleAction` is the
off-diagonal (odd) component `natZ2Grading ℂ z2Odd`. -/
theorem charGrading_z2BereleAction_sign :
    Algebra.charGrading ℂ z2BereleAction (Additive.ofMul z2SignCharComplex) =
      natZ2Grading ℂ z2Odd := by
  ext A
  rw [Algebra.mem_charGrading_iff, mem_natZ2Grading_odd_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h00, h11⟩ g ↦ ?_⟩
  · have hg := h (Multiplicative.ofAdd (1 : ZMod 2))
    rw [z2BereleAction_ofAdd_one_apply, toMul_ofMul, coe_z2SignCharComplex_ofAdd_one] at hg
    have h00 : A 0 0 = -A 0 0 := by simpa using congrFun (congrFun hg 0) 0
    have h11 : A 1 1 = -A 1 1 := by simpa using congrFun (congrFun hg 1) 1
    exact ⟨CharZero.eq_neg_self_iff.mp h00, CharZero.eq_neg_self_iff.mp h11⟩
  · rcases z2_cases g with rfl | rfl
    · rw [z2BereleAction_one, AlgEquiv.one_apply, toMul_ofMul, coe_z2SignCharComplex_one,
        one_smul]
    · rw [z2BereleAction_ofAdd_one_apply, toMul_ofMul, coe_z2SignCharComplex_ofAdd_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11]

end ExemploBerele

/-! ### 5. Action–Grading Duality over $\mathbb{C}$ (`\label{Dualidade1}`–`\label{Prop}`) -/

section DualityComplex

attribute [local instance] Algebra.hasEnoughRootsOfUnity_complex

/-- Sharp `\label{Dualidade1}` subspace characterization (`charAction` direction): a
$\mathbb{C}$-subspace `V` is $G$-graded if and only if it is invariant under
`GradedAlgebra.charAction ℂ 𝒜`. -/
theorem isHomogeneous_submodule_iff_invariant_complex
    {G A : Type*} [CommGroup G] [Finite G] [DecidableEq G]
    [Semiring A] [Algebra ℂ A] (𝒜 : Additive G → Submodule ℂ A) [GradedAlgebra 𝒜]
    (V : Submodule ℂ A) :
    DirectSum.SetLike.IsHomogeneous 𝒜 V ↔
      ∀ χ : G →* ℂˣ, ∀ a ∈ V, GradedAlgebra.charAction ℂ 𝒜 χ a ∈ V :=
  GradedAlgebra.isHomogeneous_submodule_iff_invariant 𝒜 V

/-- Sharp `\label{Dualidade1}` subspace characterization (`charGrading` direction): a
$\mathbb{C}$-subspace `V` is homogeneous for `Algebra.charGrading ℂ φ` if and only if it is
$G$-invariant under `φ`. -/
theorem isHomogeneous_submodule_charGrading_iff_invariant_complex
    {G A : Type*} [CommGroup G] [Finite G] [DecidableEq (G →* ℂˣ)]
    [Semiring A] [Algebra ℂ A] (φ : G →* (A ≃ₐ[ℂ] A)) (V : Submodule ℂ A) :
    DirectSum.SetLike.IsHomogeneous (Algebra.charGrading ℂ φ) V ↔
      ∀ g : G, ∀ a ∈ V, φ g a ∈ V :=
  Algebra.isHomogeneous_submodule_charGrading_iff φ V

/-- Sharp `\label{Dualidade1}` homogeneous-element characterization (`charAction` direction): an
element `a : A` is homogeneous for `𝒜` if and only if it is a common eigenvector for *all*
characters $\chi \in \widehat{G}$. -/
theorem isHomogeneous_elem_iff_common_eigenvector_complex
    {G A : Type*} [CommGroup G] [Finite G] [DecidableEq G]
    [Semiring A] [Algebra ℂ A] (𝒜 : Additive G → Submodule ℂ A) [GradedAlgebra 𝒜]
    (a : A) :
    SetLike.IsHomogeneousElem 𝒜 a ↔
      ∀ χ : G →* ℂˣ, ∃ c : ℂ, GradedAlgebra.charAction ℂ 𝒜 χ a = c • a := by
  refine ⟨fun ⟨g, hg⟩ χ ↦ ⟨χ g.toMul, ?_⟩, fun h ↦ ?_⟩
  · exact GradedAlgebra.charAction_coe ℂ 𝒜 g ⟨a, hg⟩ χ
  · obtain ⟨g, hg⟩ := (GradedAlgebra.isHomogeneous_elem_iff_common_eigenvector 𝒜 a).mpr h
    exact ⟨Additive.ofMul g, hg⟩

/-- Sharp `\label{Dualidade1}` homogeneous-element characterization (`charGrading` direction): an
element `a : A` is homogeneous for `Algebra.charGrading ℂ φ` if and only if it is a common
eigenvector for *all* group elements $g \in G$. -/
theorem isHomogeneousElem_charGrading_iff_common_eigenvector_complex
    {G A : Type*} [CommGroup G] [Finite G]
    [Semiring A] [Algebra ℂ A] (φ : G →* (A ≃ₐ[ℂ] A)) (a : A) :
    SetLike.IsHomogeneousElem (Algebra.charGrading ℂ φ) a ↔
      ∀ g : G, ∃ c : ℂ, φ g a = c • a :=
  Algebra.isHomogeneousElem_charGrading_iff_common_eigenvector φ a

/-- **Counterexample for Theorem 2**: on $M_2(\mathbb{C})$ equipped with
`natZ2Grading ℂ`, the matrix $M = I + e_{12}$ is an eigenvector for *some* character (namely
$\chi = 1$, with eigenvalue $c = 1$), yet $M$ is not homogeneous in `natZ2Grading ℂ`. -/
theorem dualidade1_some_chi_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1 + Matrix.single 0 1 1
    (∃ χ : Multiplicative (ZMod 2) →* ℂˣ, ∃ c : ℂ,
      GradedAlgebra.charAction ℂ (natZ2Grading ℂ) χ M = c • M) ∧
    ¬ SetLike.IsHomogeneousElem (natZ2Grading ℂ) M := by
  intro M
  refine ⟨⟨1, 1, by rw [map_one, AlgEquiv.one_apply, one_smul]⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  rcases eq_zero_or_eq_z2Odd d with rfl | rfl
  · rw [mem_natZ2Grading_zero_iff] at hd
    have h01 : M 0 1 = 1 := by simp [M]
    exact one_ne_zero (h01.symm.trans hd.1)
  · rw [mem_natZ2Grading_odd_iff] at hd
    have h00 : M 0 0 = 1 := by simp [M]
    exact one_ne_zero (h00.symm.trans hd.1)

/-- Dual counterexample for `\label{Dualidade1}` (`charGrading` direction): on $M_2(\mathbb{C})$
with `z2BereleAction`, $M = I + e_{12}$ is an eigenvector for *some* $g \in \mathbb{Z}_2$ ($g = 1$),
yet $M$ is not homogeneous in `Algebra.charGrading ℂ z2BereleAction`. -/
theorem dualidade1_charGrading_some_g_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1 + Matrix.single 0 1 1
    (∃ g : Multiplicative (ZMod 2), ∃ c : ℂ, z2BereleAction g M = c • M) ∧
    ¬ SetLike.IsHomogeneousElem (Algebra.charGrading ℂ z2BereleAction) M := by
  intro M
  refine ⟨⟨1, 1, by rw [map_one, AlgEquiv.one_apply, one_smul]⟩, fun ⟨χ, hχ⟩ ↦ ?_⟩
  rcases z2_complex_char_cases χ.toMul with htriv | hsign
  · have h0 : χ = 0 := Additive.toMul.injective (htriv.trans toMul_zero.symm)
    rw [h0, charGrading_z2BereleAction_zero] at hχ
    exact dualidade1_some_chi_counterexample.2 ⟨z2Even, hχ⟩
  · have hs : χ = Additive.ofMul z2SignCharComplex := Additive.toMul.injective hsign
    rw [hs, charGrading_z2BereleAction_sign] at hχ
    exact dualidade1_some_chi_counterexample.2 ⟨z2Odd, hχ⟩

/-- **`\label{acao_graduacao}`**: an algebra homomorphism $\psi : \mathbb{C}\langle X; G\rangle \to
A$ is $G$-equivariant if and only if it is a homomorphism of $\widehat{G}$-graded algebras. -/
theorem isGEquivariant_iff_isGradedHom_complex {X G A : Type*} [CommGroup G] [Finite G]
    [Semiring A] [Algebra ℂ A] (φ : G →* (A ≃ₐ[ℂ] A))
    (ψ : FreeAlgebra ℂ (X × G) →ₐ[ℂ] A) :
    (∀ (g : G) (f : FreeAlgebra ℂ (X × G)),
        ψ (FreeAlgebra.groupActionHom ℂ X G g f) = φ g (ψ f)) ↔
      ∀ (χ : Additive (G →* ℂˣ)) (f : FreeAlgebra ℂ (X × G)),
        f ∈ Algebra.charGrading ℂ (FreeAlgebra.groupActionHom ℂ X G) χ →
          ψ f ∈ Algebra.charGrading ℂ φ χ :=
  FreeAlgebra.isGEquivariant_iff_isGradedHom φ ψ

/-- **`\label{Dualidade2}` (universal freeness on $\widetilde{X} = \{x^{e_\chi}\}$; cf. `X = ℕ` for
countable rank)**: with respect to `Algebra.charGrading ℂ (FreeAlgebra.groupActionHom ℂ X G)`,
`FreeAlgebra ℂ (X × G)` is the free $\widehat{G}$-graded $\mathbb{C}$-algebra freely generated
by the character projections $x^{e_\chi}$. -/
theorem freeGAlgebra_existsUnique_gradedAlgHom {X G A : Type*} [CommGroup G] [Fintype G]
    [DecidableEq (G →* ℂˣ)] [Semiring A] [Algebra ℂ A]
    (𝒜 : Additive (G →* ℂˣ) → Submodule ℂ A) [GradedAlgebra 𝒜]
    (v : X × (G →* ℂˣ) → A) (hv : GradedAlgebra.IsGradedValuation 𝒜 v) :
    ∃! ψ : Algebra.charGrading ℂ (FreeAlgebra.groupActionHom ℂ X G) →ₐᵍ[ℂ] 𝒜,
      ∀ (x : X) (χ : G →* ℂˣ),
        ψ (Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ X G)
          (MonoidAlgebra.charIdem χ) (FreeAlgebra.ι ℂ (x, 1))) = v (x, χ) := by
  let e := FreeAlgebra.freeGAlgEquivGraded ℂ X G
  refine ⟨(FreeAlgebra.liftGradedAlgHom 𝒜 v hv).comp e.toGradedAlgHom, fun x χ ↦ ?_,
    fun ψ hψ ↦ ?_⟩
  · change FreeAlgebra.liftGradedAlgHom 𝒜 v hv
      (e (Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ X G)
        (MonoidAlgebra.charIdem χ) (FreeAlgebra.ι ℂ (x, 1)))) = v (x, χ)
    rw [FreeAlgebra.freeGAlgEquivGraded_charIdem_ι, FreeAlgebra.liftGradedAlgHom_ι]
  · have heq : ψ.comp e.symmToGradedAlgHom = FreeAlgebra.liftGradedAlgHom 𝒜 v hv := by
      refine FreeAlgebra.gradedAlgHom_ext 𝒜 fun ⟨x, χ⟩ ↦ ?_
      change ψ (e.symm (FreeAlgebra.ι ℂ (x, χ))) = FreeAlgebra.liftGradedAlgHom 𝒜 v hv _
      rw [FreeAlgebra.freeGAlgEquivGraded_symm_ι, FreeAlgebra.liftGradedAlgHom_ι]
      exact hψ x χ
    have hcomp := congrArg (fun f : FreeAlgebra.gradedGrading ℂ X (G →* ℂˣ) →ₐᵍ[ℂ] 𝒜 ↦
      f.comp e.toGradedAlgHom) heq
    simpa [GradedAlgHom.comp_assoc, GradedAlgEquiv.symm_comp_toGradedAlgHom] using hcomp

/-- **`\label{Dualidade2}` (ideal equality)**: duality identifying ordinary $G$-identities of
`(A, φ)` with ordinary $\widehat{G}$-graded identities of `(A, Algebra.charGrading ℂ φ)` under
`FreeAlgebra.freeGAlgEquivGraded ℂ X G`. -/
theorem gTIdeal_eq_comap_gradedTIdeal_complex {X G A : Type*} [CommGroup G] [Finite G]
    [DecidableEq (G →* ℂˣ)] [Ring A] [Algebra ℂ A] (φ : G →* (A ≃ₐ[ℂ] A))
    (f : FreeAlgebra ℂ (X × G)) :
    f ∈ Algebra.gTIdeal ℂ X φ ↔
      FreeAlgebra.freeGAlgEquivGraded ℂ X G f ∈
        GradedAlgebra.gradedTIdeal ℂ X (Algebra.charGrading ℂ φ) :=
  Algebra.gTIdeal_eq_comap_gradedTIdeal φ f

/-- In the free $G$-pair `(FreeAlgebra ℂ (X × G), FreeAlgebra.freeLieGSubalgebra ℂ X G)`, the free
Lie $G$-subalgebra inherits the $\widehat{G}$-character grading `Algebra.charGrading`. -/
theorem freeGAlgebra_freePair_isHomogeneous {X G : Type*} [CommGroup G] [Finite G]
    [DecidableEq (G →* ℂˣ)] :
    DirectSum.SetLike.IsHomogeneous
      (Algebra.charGrading ℂ (FreeAlgebra.groupActionHom ℂ X G))
      (FreeAlgebra.freeLieGSubalgebra ℂ X G) := by
  rw [Algebra.isHomogeneous_lieSubalgebra_charGrading_iff]
  exact fun g _ hf ↦ FreeAlgebra.groupActionHom_mem_freeLieGSubalgebra g hf

/-- A Lie subalgebra `L` of `A` inherits the $\widehat{G}$-character grading
`Algebra.charGrading ℂ φ` if and only if `(A, L)` is a $G$-pair under `φ`. -/
theorem isHomogeneous_lieSubalgebra_charGrading_iff_complex {G A : Type*} [CommGroup G]
    [Finite G] [DecidableEq (G →* ℂˣ)] [Ring A] [Algebra ℂ A] (φ : G →* (A ≃ₐ[ℂ] A))
    (L : LieSubalgebra ℂ A) :
    DirectSum.SetLike.IsHomogeneous (Algebra.charGrading ℂ φ) L ↔
      Algebra.IsGInvariantLieSubalgebra φ L :=
  Algebra.isHomogeneous_lieSubalgebra_charGrading_iff φ L

/-- **`\label{Dualidade2_fraca}` (universal freeness of the free graded pair on
$\widetilde{X} = \{x^{e_\chi}\}$; cf. `X = ℕ` for countable rank)**: every graded valuation
`v : X × (G →* ℂˣ) → A` taking values in a Lie subalgebra `L` (in particular any
$\widehat{G}$-graded Lie subalgebra) extends uniquely to a $\widehat{G}$-graded algebra
homomorphism out of `FreeAlgebra ℂ (X × G)` mapping `FreeAlgebra.freeLieGSubalgebra ℂ X G` into
`L`; together with `freeGAlgebra_freePair_isHomogeneous` and
`isHomogeneous_lieSubalgebra_charGrading_iff_complex`, this witnesses universal freeness of the
free $\widehat{G}$-graded pair. -/
theorem freeGPair_existsUnique_gradedPairHom {X G A : Type*} [CommGroup G] [Fintype G]
    [DecidableEq (G →* ℂˣ)] [Ring A] [Algebra ℂ A]
    (𝒜 : Additive (G →* ℂˣ) → Submodule ℂ A) [GradedAlgebra 𝒜]
    (L : LieSubalgebra ℂ A)
    (v : X × (G →* ℂˣ) → A) (hv : GradedAlgebra.IsGradedValuation 𝒜 v)
    (hvL : ∀ p : X × (G →* ℂˣ), v p ∈ L) :
    ∃! ψ : Algebra.charGrading ℂ (FreeAlgebra.groupActionHom ℂ X G) →ₐᵍ[ℂ] 𝒜,
      (∀ u ∈ FreeAlgebra.freeLieGSubalgebra ℂ X G, ψ u ∈ L) ∧
      ∀ (x : X) (χ : G →* ℂˣ),
        ψ (Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ X G)
          (MonoidAlgebra.charIdem χ) (FreeAlgebra.ι ℂ (x, 1))) = v (x, χ) := by
  obtain ⟨ψ, hψ_val, hψ_uniq⟩ := freeGAlgebra_existsUnique_gradedAlgHom 𝒜 v hv
  have hlie : ∀ u ∈ FreeAlgebra.freeLieGSubalgebra ℂ X G, ψ u ∈ L := by
    intro u hu
    have hw : FreeAlgebra.freeGAlgEquivGraded ℂ X G u ∈
        FreeAlgebra.freeLieGSubalgebra ℂ X (G →* ℂˣ) :=
      (FreeAlgebra.freeGAlgEquivGraded_mem_freeLie_iff u).mpr hu
    rw [FreeAlgebra.freeLieGSubalgebra_def] at hw
    let ψ' : FreeAlgebra.gradedGrading ℂ X (G →* ℂˣ) →ₐᵍ[ℂ] 𝒜 :=
      ψ.comp (FreeAlgebra.freeGAlgEquivGraded ℂ X G).symmToGradedAlgHom
    have hψ' : ∀ p : X × (G →* ℂˣ), ψ' (FreeAlgebra.ι ℂ p) = v p := fun ⟨x, χ⟩ ↦ by
      change ψ ((FreeAlgebra.freeGAlgEquivGraded ℂ X G).symm (FreeAlgebra.ι ℂ (x, χ))) = _
      rw [FreeAlgebra.freeGAlgEquivGraded_symm_ι, hψ_val]
    have hmap : ∀ w ∈ LieSubalgebra.lieSpan ℂ (FreeAlgebra ℂ (X × (G →* ℂˣ)))
        (Set.range (FreeAlgebra.ι ℂ)), ψ' w ∈ L := by
      intro w hw_mem
      induction hw_mem using LieSubalgebra.lieSpan_induction with
      | mem _ hp =>
        rcases hp with ⟨p, rfl⟩
        rw [hψ' p]
        exact hvL p
      | zero => rw [map_zero]; exact L.zero_mem
      | add _ _ _ _ ha hb => rw [map_add]; exact L.add_mem ha hb
      | smul r _ _ ha => rw [map_smul]; exact L.smul_mem r ha
      | lie a b _ _ ha hb =>
        change ψ' (a * b - b * a) ∈ L
        rw [map_sub, map_mul, map_mul]
        exact L.lie_mem ha hb
    have hEq : ψ' (FreeAlgebra.freeGAlgEquivGraded ℂ X G u) = ψ u := by
      change ψ ((FreeAlgebra.freeGAlgEquivGraded ℂ X G).symm
        (FreeAlgebra.freeGAlgEquivGraded ℂ X G u)) = ψ u
      rw [GradedAlgEquiv.symm_apply_apply]
    exact hEq ▸ hmap _ hw
  exact ⟨ψ, ⟨hlie, hψ_val⟩, fun φ ⟨_, hφ_val⟩ ↦ hψ_uniq φ hφ_val⟩

/-- **`\label{Dualidade2_fraca}` (ideal equality)**: duality identifying weak $G$-identities of a
$G$-pair `(A, L, φ)` with weak $\widehat{G}$-graded identities of `(A, L, Algebra.charGrading ℂ φ)`
under `FreeAlgebra.freeGAlgEquivGraded ℂ X G`. -/
theorem weakGTIdeal_eq_comap_weakGradedTIdeal_complex {X G A : Type*} [CommGroup G] [Finite G]
    [DecidableEq (G →* ℂˣ)] [Ring A] [Algebra ℂ A] {φ : G →* (A ≃ₐ[ℂ] A)}
    {L : LieSubalgebra ℂ A} (hL : Algebra.IsGInvariantLieSubalgebra φ L)
    (f : FreeAlgebra ℂ (X × G)) :
    f ∈ Algebra.weakGTIdeal ℂ X φ L ↔
      FreeAlgebra.freeGAlgEquivGraded ℂ X G f ∈
        GradedAlgebra.weakGradedTIdeal ℂ X (Algebra.charGrading ℂ φ) L :=
  Algebra.weakGTIdeal_eq_comap_weakGradedTIdeal hL f

/-- **`\label{Prop}`** (specialized to $\mathbb{C}$ from `sl2WeakZ2GradedIdeal_eq_span`): the
three identities $[y_0, y_1]$, $z_0 z_1 z_2 - z_2 z_1 z_0$, and $y_0 z_0 + z_0 y_0$ form a basis
of the weak $\mathbb{Z}_2$-graded identities of $(M_2(\mathbb{C}), \mathfrak{sl}_2(\mathbb{C}))$.
-/
theorem sl2WeakZ2GradedIdeal_eq_span_complex :
    GradedAlgebra.weakGradedTIdeal ℂ ℕ (natZ2Grading ℂ)
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) =
      FreeAlgebra.weakGradedTIdealSpan ℂ (sl2Z2GradedBasis ℂ) :=
  sl2WeakZ2GradedIdeal_eq_span ℂ

end DualityComplex

end Papers.arxiv_2402_13986
