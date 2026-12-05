module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingzhong Xu, "On Oliver's $p$-group
   conjecture for Sylow subgroups of unitary groups", arXiv:2412.02195 (v1),
   https://arxiv.org/abs/2412.02195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.OliverSubgroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2412_02195.OddUnitarySylow
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Semidirect Product, Self-Centralizer, and Oliver Subgroup for Odd Unitary Sylow Subgroups

This module formalizes Theorems 3.7, 3.8, and 3.9 of Section 3.2 ($n = 2m + 1$ in defining
characteristic $q = p^f$) of Xingzhong Xu, *On Oliver's $p$-group conjecture for Sylow subgroups
of unitary groups* (`arXiv:2412.02195v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main Definitions

* `Papers.arxiv_2412_02195.oddNormalSubgroupA`,
  `Papers.arxiv_2412_02195.oddNormalAbelianSubgroupA0`, and
  `Papers.arxiv_2412_02195.oddComplementSubgroupD`: the normal subgroups $\mathcal{A}$,
  $\mathcal{A}_0$ and the complement $\mathcal{D}$ in $\mathcal{S}_{2m+1}$.
* `Papers.arxiv_2412_02195.oddTransvectionSubgroup`: the normal subgroups
  $\widetilde{\mathcal{N}}_{ij} \trianglelefteq \mathcal{S}_{2m+1}$ for $j < i < m$.

## Main Results

* `Papers.arxiv_2412_02195.oddNormalAbelianSubgroupA0_normal`,
  `Papers.arxiv_2412_02195.commutator_oddNormalAbelian_eq_commutator_complement`, and
  `Papers.arxiv_2412_02195.oddLowerUnitriangularUnitaryMulEquivSemidirect`:
  Theorem 3.7 (normality, commutator reduction, and $\mathcal{S}_{2m+1} \simeq* \mathcal{A} \rtimes
  \mathcal{D}$).
* `Papers.arxiv_2412_02195.centralizer_oddNormalSubgroupA_le`: Theorem 3.8
  ($C_{\mathcal{S}}(\mathcal{A}) \le \mathcal{A}_0$ for $m \ge 2$).
* `Papers.arxiv_2412_02195.oliverSubgroup_oddLowerUnitriangularUnitary_eq_top` and
  `Papers.arxiv_2412_02195.thompsonSubgroup_le_oliverSubgroup_oddLowerUnitriangularUnitary`:
  Theorem 3.9 ($\mathfrak{X}(\mathcal{S}) = \mathcal{S}$ and $J(\mathcal{S}) \le
  \mathfrak{X}(\mathcal{S})$ for $p \ge 5$).
-/

@[expose] public section

namespace Papers.arxiv_2412_02195

open Matrix
open scoped commutatorElement

private theorem mat_inv_one {m : ℕ} {R : Type*} [CommRing R] :
    (1 : Matrix (Fin m) (Fin m) R)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.one_mul 1)

private theorem zero_row_map_frobeniusConj (m p f : ℕ) [Fact p.Prime] :
    ((0 : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))).map (frobeniusConj p f)) = 0 := by
  ext i j; exact map_zero (frobeniusConj p f)

private theorem group_inv_mul_eq_mul_inv {G : Type*} [Group G] {a₁ d₁ a₂ d₂ : G}
    (h : a₁ * d₁ = a₂ * d₂) : a₂⁻¹ * a₁ = d₂ * d₁⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]

/-! ### Normal Subgroups $\mathcal{A}_0, \mathcal{A}$, Commutators, and
$\mathcal{S} \simeq* \mathcal{A} \rtimes \mathcal{D}$ (Theorem 3.7) -/

section NormalSubgroupsAndSemidirect

variable {m p f : ℕ} [Fact p.Prime]

private theorem isConjSkewPersymmetric_comm_term
    (α α' : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))) :
    IsConjSkewPersymmetric p f
      (skewDiagMatrix m (GaloisField p (f * 2)) * (α'.map (frobeniusConj p f))ᵀ * α -
        skewDiagMatrix m (GaloisField p (f * 2)) * (α.map (frobeniusConj p f))ᵀ * α') := by
  rw [isConjSkewPersymmetric_def, Matrix.map_sub _ (map_sub _), flipTranspose_sub,
    odd_flipTranspose_skewDiag_mul_star_mul α' α,
    odd_flipTranspose_skewDiag_mul_star_mul α α']; abel

private theorem oddBlockElem_one_mul_eq
    {P P' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α α' : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    (hP : IsAlphaConjSkewPersymmetric p f α P)
    (hP' : IsAlphaConjSkewPersymmetric p f α' P') :
    (oddBlockElem m p f isLowerUnitriangular_one hP *
      oddBlockElem m p f isLowerUnitriangular_one hP').1.1.1 =
      oddBlockMat m p f 1 (P + P' - skewDiagMatrix m (GaloisField p (f * 2)) *
        (α.map (frobeniusConj p f))ᵀ * α') (α + α') := by
  have h := oddBlockMat_mul_one_right (m := m) (p := p) (f := f) (D := 1) (P := P) (α := α)
    isLowerUnitriangular_one.isUnit_det P' α'
  have hP_eq : P - skewDiagMatrix m (GaloisField p (f * 2)) * (α.map (frobeniusConj p f))ᵀ * α' +
      P' = P + P' - skewDiagMatrix m (GaloisField p (f * 2)) * (α.map (frobeniusConj p f))ᵀ * α' :=
    by abel
  change (oddBlockElem m p f isLowerUnitriangular_one hP).1.1.1 *
    (oddBlockElem m p f isLowerUnitriangular_one hP').1.1.1 = _
  rw [oddBlockElem_val_val, oddBlockElem_val_val]
  simpa only [hP_eq] using h

private theorem oddA0Elem_mul
    {P₁ P₂ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (h₁ : IsConjSkewPersymmetric p f P₁) (h₂ : IsConjSkewPersymmetric p f P₂) :
    oddA0Elem h₁ * oddA0Elem h₂ = oddA0Elem (odd_isConjSkewPersymmetric_add h₁ h₂) := by
  apply oddBlockElem_ext
  have h := oddBlockElem_one_mul_eq
    ((isAlphaConjSkewPersymmetric_zero_iff p f P₁).mpr h₁)
    ((isAlphaConjSkewPersymmetric_zero_iff p f P₂).mpr h₂)
  rw [oddA0Elem_def, oddA0Elem_def, oddA0Elem_val_val]
  simpa only [Matrix.mul_zero, sub_zero, add_zero] using h

private theorem oddA0Elem_inv
    {P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))} (h : IsConjSkewPersymmetric p f P) :
    (oddA0Elem h)⁻¹ = oddA0Elem (odd_isConjSkewPersymmetric_neg h) := by
  refine (eq_inv_of_mul_eq_one_right ?_).symm
  rw [oddA0Elem_mul]; apply oddBlockElem_ext
  rw [oddA0Elem_val_val, add_neg_cancel, oddBlockMat_one]; rfl

private theorem oddBlockElem_mul_exists
    {D₁ D₂ P₁ P₂ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α₁ α₂ : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    (hD₁ : IsLowerUnitriangular D₁) (hP₁ : IsAlphaConjSkewPersymmetric p f α₁ P₁)
    (hD₂ : IsLowerUnitriangular D₂) (hP₂ : IsAlphaConjSkewPersymmetric p f α₂ P₂) :
    ∃ (P₃ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
      (α₃ : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2)))
      (hP₃ : IsAlphaConjSkewPersymmetric p f α₃ P₃),
      oddBlockElem m p f hD₁ hP₁ * oddBlockElem m p f hD₂ hP₂ =
        oddBlockElem m p f (oddLowerUnitriangular_mul hD₁ hD₂) hP₃ := by
  obtain ⟨D₃, P₃, α₃, hD₃, hP₃, hblock⟩ := (mem_oddLowerUnitriangularUnitary_iff_exists_block _).mp
    (oddBlockElem m p f hD₁ hP₁ * oddBlockElem m p f hD₂ hP₂).2
  have hD₃_eq := oddBlockElem_mul_D_eq
    (Subtype.ext hblock : oddBlockElem m p f hD₁ hP₁ * oddBlockElem m p f hD₂ hP₂ =
      oddBlockElem m p f hD₃ hP₃)
  subst hD₃_eq; exact ⟨P₃, α₃, hP₃, Subtype.ext hblock⟩

private theorem oddBlockElem_inv_exists
    {D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    (hD : IsLowerUnitriangular D) (hP : IsAlphaConjSkewPersymmetric p f α P) :
    ∃ (P₁ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
      (α₁ : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2)))
      (hP₁ : IsAlphaConjSkewPersymmetric p f α₁ P₁),
      (oddBlockElem m p f hD hP)⁻¹ = oddBlockElem m p f (oddLowerUnitriangular_inv hD) hP₁ := by
  let x := oddBlockElem m p f hD hP
  obtain ⟨D₁, P₁, α₁, hD₁, hP₁, hinv_eq⟩ :=
    (mem_oddLowerUnitriangularUnitary_iff_exists_block x.1⁻¹).mp (oddLowerUnitriangular_inv x.2)
  have hD₁_eq := oddBlockElem_inv_D_eq hinv_eq; subst hD₁_eq
  exact ⟨P₁, α₁, hP₁, Subtype.ext hinv_eq⟩

private theorem oddBlockElem_conj_D_eq
    {D E P P' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α α' : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    (hD : IsLowerUnitriangular D) (hP : IsAlphaConjSkewPersymmetric p f α P)
    (hE : IsLowerUnitriangular E) (hP' : IsAlphaConjSkewPersymmetric p f α' P') :
    ∃ (P₂ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
      (α₂ : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2)))
      (hP₂ : IsAlphaConjSkewPersymmetric p f α₂ P₂),
      oddBlockElem m p f hE hP' * oddBlockElem m p f hD hP *
        (oddBlockElem m p f hE hP')⁻¹ =
        oddBlockElem m p f
          (oddLowerUnitriangular_mul (oddLowerUnitriangular_mul hE hD)
            (oddLowerUnitriangular_inv hE)) hP₂ := by
  obtain ⟨P₀, α₀, hP₀, h1⟩ := oddBlockElem_mul_exists hE hP' hD hP
  obtain ⟨P₁, α₁, hP₁, h2⟩ := oddBlockElem_inv_exists hE hP'
  obtain ⟨P₂, α₂, hP₂, h3⟩ := oddBlockElem_mul_exists (oddLowerUnitriangular_mul hE hD) hP₀
    (oddLowerUnitriangular_inv hE) hP₁
  exact ⟨P₂, α₂, hP₂, by rw [h1, h2, h3]⟩

private theorem oddBlockElem_one_mul_mem
    {P P' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α α' : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    (hP : IsAlphaConjSkewPersymmetric p f α P)
    (hP' : IsAlphaConjSkewPersymmetric p f α' P') :
    ∃ (P'' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
      (α'' : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2)))
      (hP'' : IsAlphaConjSkewPersymmetric p f α'' P''),
      oddBlockElem m p f isLowerUnitriangular_one hP *
        oddBlockElem m p f isLowerUnitriangular_one hP' =
        oddBlockElem m p f isLowerUnitriangular_one hP'' := by
  let Q := skewDiagMatrix m (GaloisField p (f * 2)); let σ := frobeniusConj p f
  have hP_new : IsAlphaConjSkewPersymmetric p f (α + α') (P + P' - Q * (α.map σ)ᵀ * α') := by
    rw [isAlphaConjSkewPersymmetric_def] at hP hP' ⊢
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), flipTranspose_sub,
      flipTranspose_add, Matrix.map_add _ (map_add _), Matrix.transpose_add,
      odd_flipTranspose_skewDiag_mul_star_mul α α']
    simp only [Matrix.mul_add, Matrix.add_mul]
    calc P + P' - Q * (α.map σ)ᵀ * α' +
          (flipTranspose (P.map σ) + flipTranspose (P'.map σ) - Q * (α'.map σ)ᵀ * α)
        = (P + flipTranspose (P.map σ)) + (P' + flipTranspose (P'.map σ)) -
            Q * (α.map σ)ᵀ * α' - Q * (α'.map σ)ᵀ * α := by abel
      _ = -(Q * (α.map σ)ᵀ * α + Q * (α'.map σ)ᵀ * α +
            (Q * (α.map σ)ᵀ * α' + Q * (α'.map σ)ᵀ * α')) := by rw [hP, hP']; abel
  exact ⟨P + P' - Q * (α.map σ)ᵀ * α', α + α', hP_new,
    oddBlockElem_ext (oddBlockElem_one_mul_eq hP hP')⟩

private theorem oddBlockElem_one_inv_mem
    {P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    (hP : IsAlphaConjSkewPersymmetric p f α P) :
    ∃ (P' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
      (α' : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2)))
      (hP' : IsAlphaConjSkewPersymmetric p f α' P'),
      (oddBlockElem m p f isLowerUnitriangular_one hP)⁻¹ =
        oddBlockElem m p f isLowerUnitriangular_one hP' := by
  let Q := skewDiagMatrix m (GaloisField p (f * 2)); let σ := frobeniusConj p f
  have hP_inv : IsAlphaConjSkewPersymmetric p f (-α) (-P - Q * (α.map σ)ᵀ * α) := by
    rw [isAlphaConjSkewPersymmetric_def] at hP ⊢
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_neg _ (map_neg _), flipTranspose_sub,
      flipTranspose_neg, Matrix.map_neg _ (map_neg _), Matrix.transpose_neg,
      odd_flipTranspose_skewDiag_mul_star_mul α α]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    calc -P - Q * (α.map σ)ᵀ * α + (-flipTranspose (P.map σ) - Q * (α.map σ)ᵀ * α)
        = -(P + flipTranspose (P.map σ)) - Q * (α.map σ)ᵀ * α - Q * (α.map σ)ᵀ * α := by abel
      _ = -(Q * (α.map σ)ᵀ * α) := by rw [hP]; abel
  refine ⟨-P - Q * (α.map σ)ᵀ * α, -α, hP_inv, (eq_inv_of_mul_eq_one_right ?_).symm⟩
  apply oddBlockElem_ext
  have hmul := oddBlockElem_one_mul_eq hP hP_inv
  simp only [Matrix.mul_neg, add_neg_cancel, sub_neg_eq_add] at hmul
  have hzero : P + (-P - Q * (α.map σ)ᵀ * α) + Q * (α.map σ)ᵀ * α = 0 := by abel
  rwa [hzero, oddBlockMat_one] at hmul

end NormalSubgroupsAndSemidirect

section NormalSubgroupsDefs

variable (m p f : ℕ) [Fact p.Prime]

/-- The normal subgroup $\mathcal{A} = \{X_{1, P, \alpha}\}$ of $\mathcal{S}_{2m+1}$. -/
noncomputable def oddNormalSubgroupA :
    Subgroup (oddLowerUnitriangularUnitary m p f) where
  carrier := {g | ∃ (P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
    (α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2)))
    (hP : IsAlphaConjSkewPersymmetric p f α P),
    g = oddBlockElem m p f (isLowerUnitriangular_one (m := Fin m)) hP}
  one_mem' := ⟨0, 0, odd_isAlphaConjSkewPersymmetric_zero m p f, (oddBlockElem_one).symm⟩
  mul_mem' := by
    rintro _ _ ⟨P, α, hP, rfl⟩ ⟨P', α', hP', rfl⟩
    exact oddBlockElem_one_mul_mem hP hP'
  inv_mem' := by rintro _ ⟨P, α, hP, rfl⟩; exact oddBlockElem_one_inv_mem hP

/-- The normal abelian subgroup $\mathcal{A}_0 = \{X_{1, P, 0}\}$ of $\mathcal{S}_{2m+1}$. -/
noncomputable def oddNormalAbelianSubgroupA0 :
    Subgroup (oddLowerUnitriangularUnitary m p f) where
  carrier := {g | ∃ (P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
    (hP : IsConjSkewPersymmetric p f P), g = oddA0Elem hP}
  one_mem' := ⟨0, odd_isConjSkewPersymmetric_zero m p f, (oddBlockElem_one).symm⟩
  mul_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨P', hP', rfl⟩
    exact ⟨P + P', odd_isConjSkewPersymmetric_add hP hP', oddA0Elem_mul hP hP'⟩
  inv_mem' := by
    rintro _ ⟨P, hP, rfl⟩; exact ⟨-P, odd_isConjSkewPersymmetric_neg hP, oddA0Elem_inv hP⟩

theorem oddNormalAbelianSubgroupA0_le_oddNormalSubgroupA :
    oddNormalAbelianSubgroupA0 m p f ≤ oddNormalSubgroupA m p f := by
  rintro _ ⟨P, hP, rfl⟩; exact ⟨P, 0, (isAlphaConjSkewPersymmetric_zero_iff p f P).mpr hP, rfl⟩

/-- The complement subgroup $\mathcal{D} = \{X_{D, 0, 0}\}$ of $\mathcal{S}_{2m+1}$. -/
noncomputable def oddComplementSubgroupD :
    Subgroup (oddLowerUnitriangularUnitary m p f) where
  carrier := {g | ∃ (D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
    (hD : IsLowerUnitriangular D), g = oddDElem hD}
  one_mem' := ⟨1, isLowerUnitriangular_one (m := Fin m), (oddBlockElem_one).symm⟩
  mul_mem' := by
    rintro _ _ ⟨D, hD, rfl⟩ ⟨D', hD', rfl⟩
    refine ⟨D * D', oddLowerUnitriangular_mul hD hD', oddBlockElem_ext ?_⟩
    change (oddDElem hD).1.1.1 * (oddDElem hD').1.1.1 =
      (oddDElem (oddLowerUnitriangular_mul hD hD')).1.1.1
    rw [oddDElem_val_val, oddDElem_val_val, oddDElem_val_val]
    simpa only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero] using
      oddBlockMat_mul (m := m) (p := p) (f := f) (D := D) (D' := D')
        (P := 0) (P' := 0) (α := 0) (α' := 0) hD.isUnit_det hD'.isUnit_det
  inv_mem' := by
    rintro _ ⟨D, hD, rfl⟩
    refine ⟨D⁻¹, oddLowerUnitriangular_inv hD, (eq_inv_of_mul_eq_one_right ?_).symm⟩
    apply oddBlockElem_ext
    change (oddDElem hD).1.1.1 * (oddDElem (oddLowerUnitriangular_inv hD)).1.1.1 = 1
    rw [oddDElem_val_val, oddDElem_val_val]
    simpa only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero,
      Matrix.mul_nonsing_inv D hD.isUnit_det, oddBlockMat_one] using
      oddBlockMat_mul (m := m) (p := p) (f := f) (D := D) (D' := D⁻¹)
        (P := 0) (P' := 0) (α := 0) (α' := 0) hD.isUnit_det
        (oddLowerUnitriangular_inv hD).isUnit_det

end NormalSubgroupsDefs

section NormalSubgroupsComm1

variable {m p f : ℕ} [Fact p.Prime]

/-- Commutator formula in $\mathcal{A}$:
$[X_{1, P, \alpha}, X_{1, P', \alpha'}] =
X_{1, Q_m \overline{\alpha'}^T \alpha - Q_m \overline{\alpha}^T \alpha', 0}$. -/
theorem commutator_oddBlockElem_one
    {P P' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α α' : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    (hP : IsAlphaConjSkewPersymmetric p f α P)
    (hP' : IsAlphaConjSkewPersymmetric p f α' P')
    (hP_comm : IsConjSkewPersymmetric p f
      (skewDiagMatrix m (GaloisField p (f * 2)) * (α'.map (frobeniusConj p f))ᵀ * α -
        skewDiagMatrix m (GaloisField p (f * 2)) * (α.map (frobeniusConj p f))ᵀ * α')) :
    ⁅oddBlockElem m p f isLowerUnitriangular_one hP,
      oddBlockElem m p f isLowerUnitriangular_one hP'⁆ =
      oddBlockElem m p f isLowerUnitriangular_one
        ((isAlphaConjSkewPersymmetric_zero_iff p f _).mpr hP_comm) := by
  let Q := skewDiagMatrix m (GaloisField p (f * 2)); let σ := frobeniusConj p f
  let x := oddBlockElem m p f isLowerUnitriangular_one hP
  let y := oddBlockElem m p f isLowerUnitriangular_one hP'
  let z := oddA0Elem hP_comm
  have hxy : x * y = z * (y * x) := by
    apply oddBlockElem_ext
    have h1 := oddBlockElem_one_mul_eq hP hP'; have h2 := oddBlockElem_one_mul_eq hP' hP
    obtain ⟨P₂, α₂, hP₂, h_eq⟩ :=
      (oddNormalSubgroupA m p f).mul_mem ⟨P', α', hP', rfl⟩ ⟨P, α, hP, rfl⟩
    have hmat2 : (y * x).1.1.1 = oddBlockMat m p f 1 P₂ α₂ :=
      (congrArg (fun g : oddLowerUnitriangularUnitary m p f ↦ g.1.1.1) h_eq).trans
        (oddBlockElem_val_val isLowerUnitriangular_one hP₂)
    rw [h2] at hmat2
    obtain ⟨_, rfl, rfl⟩ := oddBlockMat_injective isLowerUnitriangular_one.isUnit_det hmat2
    have h3 := oddBlockElem_one_mul_eq
      ((isAlphaConjSkewPersymmetric_zero_iff p f _).mpr hP_comm) hP₂
    rw [zero_row_map_frobeniusConj, Matrix.transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, sub_zero, zero_add] at h3
    have hmat : P + P' - Q * (α.map σ)ᵀ * α' =
        (Q * (α'.map σ)ᵀ * α - Q * (α.map σ)ᵀ * α') + (P' + P - Q * (α'.map σ)ᵀ * α) := by abel
    have hmul : (z * (y * x)).1.1.1 = oddBlockMat m p f 1
        ((Q * (α'.map σ)ᵀ * α - Q * (α.map σ)ᵀ * α') + (P' + P - Q * (α'.map σ)ᵀ * α))
        (α' + α) := by
      change z.1.1.1 * (y * x).1.1.1 = _
      rw [oddA0Elem_val_val, h2]
      exact h3
    rw [h1, hmul, hmat, add_comm α α']
  change ⁅x, y⁆ = z; rw [commutatorElement_def, hxy]; group

end NormalSubgroupsComm1

section NormalSubgroupsComm2

variable (m p f : ℕ) [Fact p.Prime]

/-- $[\mathcal{A}_0, \mathcal{A}] = 1$. -/
theorem commutator_oddNormalAbelianSubgroupA0_oddNormalSubgroupA :
    ⁅oddNormalAbelianSubgroupA0 m p f, oddNormalSubgroupA m p f⁆ = ⊥ := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  rintro _ ⟨P, hP, rfl⟩ _ ⟨P', α', hP', rfl⟩
  have hzero_mat :
      (skewDiagMatrix m (GaloisField p (f * 2)) * (α'.map (frobeniusConj p f))ᵀ *
          (0 : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))) -
        skewDiagMatrix m (GaloisField p (f * 2)) *
          ((0 : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))).map (frobeniusConj p f))ᵀ *
            α') = 0 := by
    rw [zero_row_map_frobeniusConj, Matrix.transpose_zero, Matrix.mul_zero,
      Matrix.mul_zero, Matrix.zero_mul, sub_self]
  have h0 := isConjSkewPersymmetric_comm_term (0 : Matrix (Fin 1) (Fin m) _) α'
  have hc := commutator_oddBlockElem_one
    ((isAlphaConjSkewPersymmetric_zero_iff p f P).mpr hP) hP' h0
  have hc1 : ⁅oddA0Elem hP, oddBlockElem m p f isLowerUnitriangular_one hP'⁆ = 1 := by
    rw [oddA0Elem_def, hc]; exact oddBlockElem_ext (by
      rw [oddBlockElem_val_val, hzero_mat, oddBlockMat_one]; rfl)
  exact (commutatorElement_eq_one_iff_mul_comm.mp hc1).symm

/-- $[\mathcal{A}, \mathcal{A}] \le \mathcal{A}_0$. -/
theorem commutator_oddNormalSubgroupA_le :
    ⁅oddNormalSubgroupA m p f, oddNormalSubgroupA m p f⁆ ≤ oddNormalAbelianSubgroupA0 m p f := by
  rw [Subgroup.commutator_le]
  rintro _ ⟨P, α, hP, rfl⟩ _ ⟨P', α', hP', rfl⟩
  rw [commutator_oddBlockElem_one hP hP' (isConjSkewPersymmetric_comm_term α α')]
  exact ⟨_, isConjSkewPersymmetric_comm_term α α', rfl⟩

/-- **Theorem 3.7(1a)**: $\mathcal{A}_0$ is commutative. -/
instance isMulCommutative_oddNormalAbelianSubgroupA0 :
    IsMulCommutative (oddNormalAbelianSubgroupA0 m p f) := by
  rw [← Subgroup.commutator_self_eq_bot_iff]
  exact le_bot_iff.mp ((Subgroup.commutator_mono_right
    (oddNormalAbelianSubgroupA0_le_oddNormalSubgroupA m p f)).trans
    (commutator_oddNormalAbelianSubgroupA0_oddNormalSubgroupA m p f).le)

end NormalSubgroupsComm2

section NormalSubgroupsComm3

variable {m p f : ℕ} [Fact p.Prime]

/-- **Theorem 3.7(2)** (Mathlib commutator `[x, y] = x * y * x⁻¹ * y⁻¹`):
$[X_{1, P, 0}, X_{D, P', \alpha}] = [X_{1, P, 0}, X_{D, 0, 0}] =
X_{1, P - D P \overline{D}^F, 0}$. -/
theorem commutator_oddNormalAbelian_eq_commutator_complement
    {D P P' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    {α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2))}
    (hP : IsConjSkewPersymmetric p f P) (hD : IsLowerUnitriangular D)
    (hP' : IsAlphaConjSkewPersymmetric p f α P')
    (hP_conj : IsConjSkewPersymmetric p f
      (P - D * P * flipTranspose (D.map (frobeniusConj p f)))) :
    ⁅oddBlockElem m p f isLowerUnitriangular_one
        ((isAlphaConjSkewPersymmetric_zero_iff p f P).mpr hP),
      oddBlockElem m p f hD hP'⁆ =
      oddBlockElem m p f isLowerUnitriangular_one
        ((isAlphaConjSkewPersymmetric_zero_iff p f _).mpr hP_conj) := by
  let σ := frobeniusConj p f
  let x := oddA0Elem hP; let d := oddDElem hD
  let a := oddBlockElem m p f isLowerUnitriangular_one hP'
  let z := oddA0Elem hP_conj
  have hsplit : oddBlockElem m p f hD hP' = d * a := by
    apply oddBlockElem_ext
    change (oddBlockElem m p f hD hP').1.1.1 = d.1.1.1 * a.1.1.1
    rw [oddBlockElem_val_val, oddDElem_val_val, oddBlockElem_val_val]
    simpa only [zero_row_map_frobeniusConj, Matrix.transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, sub_zero, zero_add] using
      (oddBlockMat_mul_one_right (m := m) (p := p) (f := f) (D := D) (P := 0) (α := 0)
        hD.isUnit_det P' α).symm
  have hxa : Commute x a := by
    have hmem := commutator_oddNormalAbelianSubgroupA0_oddNormalSubgroupA m p f
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at hmem
    exact (hmem ⟨P, hP, rfl⟩ a ⟨P', α, hP', rfl⟩).symm
  have hxd : x * d = z * (d * x) := by
    apply oddBlockElem_ext
    have h1 := oddBlockMat_mul_one_left (m := m) (p := p) (f := f) (D' := D) (P := P) (P' := 0)
      (α' := 0) hD.isUnit_det
    have h2 := oddBlockMat_mul_one_right (m := m) (p := p) (f := f) (D := D) (P := 0) (α := 0)
      hD.isUnit_det P 0
    have h3 := oddBlockMat_mul_one_left (m := m) (p := p) (f := f) (D' := D)
      (P := P - D * P * flipTranspose (D.map σ)) (P' := P) (α' := 0) hD.isUnit_det
    simp only [Matrix.mul_zero, sub_zero, add_zero, zero_add] at h1 h2 h3
    have hmat : D⁻¹ * (P - D * P * flipTranspose (D.map σ)) *
        (flipTranspose (D.map σ))⁻¹ + P = D⁻¹ * P * (flipTranspose (D.map σ))⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul D hD.isUnit_det, Matrix.one_mul, Matrix.mul_assoc P,
        Matrix.mul_nonsing_inv _ (odd_isUnit_det_flipTranspose_frobeniusConj hD.isUnit_det),
        Matrix.mul_one, sub_add_cancel]
    change x.1.1.1 * d.1.1.1 = z.1.1.1 * (d.1.1.1 * x.1.1.1)
    rw [oddA0Elem_val_val, oddDElem_val_val, oddA0Elem_val_val, h1, h2, h3, hmat]
  change ⁅x, oddBlockElem m p f hD hP'⁆ = z
  rw [hsplit, commutatorElement_def, _root_.mul_inv_rev]
  calc x * (d * a) * x⁻¹ * (a⁻¹ * d⁻¹)
      = (x * d) * a * x⁻¹ * a⁻¹ * d⁻¹ := by simp only [mul_assoc]
    _ = z * d * (x * a) * x⁻¹ * a⁻¹ * d⁻¹ := by rw [hxd]; simp only [mul_assoc]
    _ = z * d * (a * x) * x⁻¹ * a⁻¹ * d⁻¹ := by rw [hxa.eq]
    _ = z * d * (a * (x * x⁻¹) * a⁻¹) * d⁻¹ := by simp only [mul_assoc]
    _ = z := by simp only [mul_inv_cancel, mul_one, mul_inv_cancel_right]

end NormalSubgroupsComm3

section NormalSubgroupsSemidirect

variable (m p f : ℕ) [Fact p.Prime]

/-- **Theorem 3.7(1b)**: $\mathcal{A}_0$ is a normal subgroup of $\mathcal{S}_{2m+1}$. -/
instance oddNormalAbelianSubgroupA0_normal :
    (oddNormalAbelianSubgroupA0 m p f).Normal where
  conj_mem := by
    rintro _ ⟨P, hP, rfl⟩ g
    obtain ⟨D, P', α, hD, hP', hg⟩ := (mem_oddLowerUnitriangularUnitary_iff_exists_block g.1).mp g.2
    have hg_eq : g = oddBlockElem m p f hD hP' := Subtype.ext hg; subst hg_eq
    let y := oddBlockElem m p f hD hP'; let x := oddA0Elem hP
    have hP_diff : IsConjSkewPersymmetric p f
        (P - D * P * flipTranspose (D.map (frobeniusConj p f))) :=
      odd_isConjSkewPersymmetric_sub hP (odd_isConjSkewPersymmetric_conj hP)
    let w := oddA0Elem hP_diff
    have hc : ⁅x, y⁆ = w :=
      commutator_oddNormalAbelian_eq_commutator_complement hP hD hP' hP_diff
    have hconj_eq : y * x * y⁻¹ = w⁻¹ * x := by
      rw [← hc, commutatorElement_def]; group
    change y * x * y⁻¹ ∈ oddNormalAbelianSubgroupA0 m p f; rw [hconj_eq]
    exact (oddNormalAbelianSubgroupA0 m p f).mul_mem
      ((oddNormalAbelianSubgroupA0 m p f).inv_mem ⟨_, hP_diff, rfl⟩) ⟨P, hP, rfl⟩

/-- **Theorem 3.7(1c)**: $\mathcal{A}$ is a normal subgroup of $\mathcal{S}_{2m+1}$. -/
instance oddNormalSubgroupA_normal :
    (oddNormalSubgroupA m p f).Normal where
  conj_mem := by
    rintro _ ⟨P, α, hP, rfl⟩ g
    obtain ⟨D, P', α', hD, hP', hg⟩ :=
      (mem_oddLowerUnitriangularUnitary_iff_exists_block g.1).mp g.2
    have hg_eq : g = oddBlockElem m p f hD hP' := Subtype.ext hg; subst hg_eq
    obtain ⟨P₂, α₂, hP₂, hconj⟩ := oddBlockElem_conj_D_eq isLowerUnitriangular_one hP hD hP'
    have hD1 : (D * 1) * D⁻¹ = 1 := by
      rw [Matrix.mul_one, Matrix.mul_nonsing_inv D hD.isUnit_det]
    rw [hconj]; refine ⟨P₂, α₂, hP₂, oddBlockElem_ext ?_⟩
    rw [oddBlockElem_val_val, oddBlockElem_val_val, hD1]

/-- $\mathcal{A}$ and $\mathcal{D}$ are complementary subgroups of $\mathcal{S}_{2m+1}$. -/
theorem oddNormalSubgroupA_isComplement'_oddComplementSubgroupD :
    (oddNormalSubgroupA m p f).IsComplement' (oddComplementSubgroupD m p f) := by
  rw [Subgroup.isComplement'_def]; refine ⟨?_, ?_⟩
  · rintro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ heq; dsimp only at heq
    have hAD : a₂.1⁻¹ * a₁.1 ∈ oddComplementSubgroupD m p f := by
      rw [group_inv_mul_eq_mul_inv heq]
      exact (oddComplementSubgroupD m p f).mul_mem d₂.2
        ((oddComplementSubgroupD m p f).inv_mem d₁.2)
    have hA : a₂.1⁻¹ * a₁.1 ∈ oddNormalSubgroupA m p f :=
      (oddNormalSubgroupA m p f).mul_mem ((oddNormalSubgroupA m p f).inv_mem a₂.2) a₁.2
    obtain ⟨P, α, hP, h1⟩ := hA; obtain ⟨D, hD, h2⟩ := hAD; rw [h1] at h2
    obtain ⟨rfl, rfl, rfl⟩ := oddBlockElem_inj h2
    have ha_val : a₁.1 = a₂.1 := (eq_of_inv_mul_eq_one (h1.trans oddBlockElem_one)).symm
    exact Prod.ext (Subtype.ext ha_val) (Subtype.ext (mul_left_cancel (ha_val ▸ heq)))
  · intro g
    obtain ⟨D, P, α, hD, hP, hg⟩ := (mem_oddLowerUnitriangularUnitary_iff_exists_block g.1).mp g.2
    let d : oddComplementSubgroupD m p f := ⟨oddDElem hD, ⟨D, hD, rfl⟩⟩
    let a : oddNormalSubgroupA m p f :=
      ⟨oddBlockElem m p f isLowerUnitriangular_one hP, ⟨P, α, hP, rfl⟩⟩
    have hg_da : g = d.1 * a.1 := by
      rw [Subtype.ext hg]; apply oddBlockElem_ext
      change (oddBlockElem m p f hD hP).1.1.1 = d.1.1.1.1 * a.1.1.1.1
      rw [oddBlockElem_val_val, oddDElem_val_val, oddBlockElem_val_val]
      simpa only [zero_row_map_frobeniusConj, Matrix.transpose_zero, Matrix.mul_zero,
        Matrix.zero_mul, sub_zero, zero_add] using
        (oddBlockMat_mul_one_right (m := m) (p := p) (f := f) (D := D) (P := 0) (α := 0)
          hD.isUnit_det P α).symm
    refine ⟨(⟨d.1 * a.1 * d.1⁻¹, (oddNormalSubgroupA_normal m p f).conj_mem a.1 a.2 d.1⟩, d), ?_⟩
    change (d.1 * a.1 * d.1⁻¹) * d.1 = g; rw [hg_da]; group

/-- **Theorem 3.7(3)**: $\mathcal{S}_{2m+1} \simeq* \mathcal{A} \rtimes \mathcal{D}$. -/
noncomputable def oddLowerUnitriangularUnitaryMulEquivSemidirect :
    oddLowerUnitriangularUnitary m p f ≃*
      (oddNormalSubgroupA m p f) ⋊[(oddNormalSubgroupA m p f).normalizerMonoidHom.comp
        (Subgroup.inclusion ((oddNormalSubgroupA m p f).normalizer_eq_top ▸ le_top))]
      (oddComplementSubgroupD m p f) :=
  (SemidirectProduct.mulEquivSubgroup
    (oddNormalSubgroupA_isComplement'_oddComplementSubgroupD m p f)).symm

end NormalSubgroupsSemidirect

/-! ### Self-Centralizing Property $C_{\mathcal{S}}(\mathcal{A}) \le \mathcal{A}_0$ (Theorem 3.8) -/

section Centralizer

private noncomputable def skewPersymmTestMat {m : ℕ} (hm : 1 ≤ m) (p f : ℕ) [Fact p.Prime]
    (s : Fin m) (a : GaloisField p (f * 2)) :
    Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) :=
  let last : Fin m := ⟨m - 1, by omega⟩; let z : Fin m := ⟨0, by omega⟩
  Matrix.of fun i j ↦
    (if i = s ∧ j = z then a else 0) -
      (if i = last ∧ j = s.rev then frobeniusConj p f a else 0)

variable {m p f : ℕ} [Fact p.Prime]

private theorem skewPersymmTestMat_isConjSkewPersymmetric (hm : 1 ≤ m)
    (s : Fin m) (a : GaloisField p (f * 2)) :
    IsConjSkewPersymmetric p f (skewPersymmTestMat hm p f s a) := by
  let last : Fin m := ⟨m - 1, by omega⟩; let z : Fin m := ⟨0, by omega⟩
  have hz_rev : z.rev = last := Fin.ext (by simp [z, last, Fin.val_rev])
  have hlast_rev : last.rev = z := Fin.ext (by simp [z, last, Fin.val_rev]; omega)
  rw [isConjSkewPersymmetric_def]; ext i j
  simp only [flipTranspose_apply, Matrix.map_apply, skewPersymmTestMat, Matrix.of_apply,
    Matrix.neg_apply, map_sub, apply_ite (frobeniusConj p f), map_zero,
    frobeniusConj_frobeniusConj, neg_sub]
  have h1 : (j.rev = s ∧ i.rev = z) ↔ (i = last ∧ j = s.rev) := by
    have hj : j.rev = s ↔ j = s.rev :=
      ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
    have hi : i.rev = z ↔ i = last := by rw [← hlast_rev, Fin.rev_inj]
    rw [hj, hi, and_comm]
  have h2 : (j.rev = last ∧ i.rev = s.rev) ↔ (i = s ∧ j = z) := by
    have hj : j.rev = last ↔ j = z := by rw [← hz_rev, Fin.rev_inj]
    rw [hj, Fin.rev_inj, and_comm]
  dsimp only [z, last] at h1 h2
  simp only [h1, h2]

private theorem testMat_identity_eq_zero_implies (hm : 1 ≤ m)
    {U : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hU_tri : ∀ i j : Fin m, i ≤ j → U i j = 0)
    (s : Fin m) (a : GaloisField p (f * 2))
    (heq : U * skewPersymmTestMat hm p f s a +
      skewPersymmTestMat hm p f s a * flipTranspose (U.map (frobeniusConj p f)) +
      U * skewPersymmTestMat hm p f s a * flipTranspose (U.map (frobeniusConj p f)) = 0)
    (r : Fin m) :
    U r s * a - (if r = ⟨m - 1, by omega⟩ then
      frobeniusConj p f a * frobeniusConj p f (U ⟨m - 1, by omega⟩ s) else 0) = 0 := by
  let last : Fin m := ⟨m - 1, by omega⟩; let z : Fin m := ⟨0, by omega⟩
  have hz_rev : z.rev = last := Fin.ext (by simp [z, last, Fin.val_rev])
  have hlast_rev : last.rev = z := Fin.ext (by simp [z, last, Fin.val_rev]; omega)
  have hU_last : ∀ x : Fin m, U x last = 0 := fun x ↦ hU_tri x last (Nat.le_sub_one_of_lt x.2)
  have hskew_apply : ∀ u v : Fin m, skewPersymmTestMat hm p f s a u v =
      (if u = s ∧ v = z then a else 0) -
        (if u = last ∧ v = s.rev then frobeniusConj p f a else 0) :=
    fun _ _ ↦ rfl
  have hUP : ∀ x b : Fin m, (U * skewPersymmTestMat hm p f s a) x b =
      if b = z then U x s * a else 0 := fun x b ↦ by
    by_cases hb : b = z
    · subst hb; simp only [↓reduceIte]; rw [Matrix.mul_apply, Finset.sum_eq_single s]
      · by_cases hs : s = last
        · subst hs; simp only [hU_last, zero_mul]
        · rw [hskew_apply]; simp only [and_self, ↓reduceIte]
          rw [ite_eq_right (fun h ↦ absurd h.1 hs), sub_zero]
      · intro k _ hks
        rw [hskew_apply, ite_eq_right (fun h ↦ absurd h.1 hks),
          ite_eq_right (fun h ↦ absurd (h.1.trans
            (Fin.rev_inj.mp (hlast_rev.trans h.2))) hks), sub_self, mul_zero]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · rw [ite_eq_right (fun h ↦ absurd h hb), Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hklast : k = last
      · subst hklast; simp only [hU_last, zero_mul]
      · rw [hskew_apply, ite_eq_right (fun h ↦ absurd h.2 hb),
          ite_eq_right (fun h ↦ absurd h.1 hklast), sub_self, mul_zero]
  have hPU : ∀ x b : Fin m,
      (skewPersymmTestMat hm p f s a * flipTranspose (U.map (frobeniusConj p f))) x b =
      if x = last then -(frobeniusConj p f a * frobeniusConj p f (U b.rev s)) else 0 :=
    fun x b ↦ by
      by_cases hx : x = last
      · subst hx; simp only [↓reduceIte]; rw [Matrix.mul_apply, Finset.sum_eq_single s.rev]
        · by_cases hs : last = s
          · subst hs; simp only [hU_last, Fin.rev_rev, flipTranspose_apply, Matrix.map_apply,
              map_zero, mul_zero, neg_zero]
          · rw [hskew_apply, ite_eq_right (fun h ↦ absurd h.1 hs), zero_sub,
              flipTranspose_apply, Matrix.map_apply, Fin.rev_rev, neg_mul]
            simp only [and_self, ↓reduceIte]
        · intro k _ hksrev
          by_cases hkz : k = z
          · subst hkz; simp only [hz_rev, hU_last, flipTranspose_apply, Matrix.map_apply,
              map_zero, mul_zero]
          · rw [hskew_apply, ite_eq_right (fun h ↦ absurd h.2 hkz),
              ite_eq_right (fun h ↦ absurd h.2 hksrev), sub_self, zero_mul]
        · intro hs; exact absurd (Finset.mem_univ s.rev) hs
      · rw [ite_eq_right (fun h ↦ absurd h hx), Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkz : k = z
        · subst hkz; simp only [hz_rev, hU_last, flipTranspose_apply, Matrix.map_apply,
            map_zero, mul_zero]
        · rw [hskew_apply, ite_eq_right (fun h ↦ absurd h.2 hkz),
            ite_eq_right (fun h ↦ absurd h.1 hx), sub_self, zero_mul]
  have hUPU : ∀ x b : Fin m,
      (U * skewPersymmTestMat hm p f s a * flipTranspose (U.map (frobeniusConj p f))) x b = 0 :=
    fun x b ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hPU k b]
      split_ifs with hk
      · subst hk; simp only [hU_last, zero_mul]
      · simp only [mul_zero]
  have hentry := congr_fun (congr_fun heq r) z
  simp only [Matrix.add_apply, hUP r z, hPU r z, hUPU r z, ↓reduceIte, add_zero, hz_rev,
    Matrix.zero_apply] at hentry
  change U r s * a + (if r = last then -(frobeniusConj p f a *
    frobeniusConj p f (U last s)) else 0) = 0 at hentry
  change U r s * a - (if r = last then
    frobeniusConj p f a * frobeniusConj p f (U last s) else 0) = 0
  split_ifs at hentry ⊢ <;> linear_combination hentry

/-- For $1 \le m$ and $f \ne 0$, $C_{\mathcal{S}}(\mathcal{A}_0) \le \mathcal{A}$. -/
theorem centralizer_oddNormalAbelianSubgroupA0_le
    (hm : 1 ≤ m) (hf : f ≠ 0) :
    Subgroup.centralizer
      (oddNormalAbelianSubgroupA0 m p f : Set (oddLowerUnitriangularUnitary m p f)) ≤
      oddNormalSubgroupA m p f := by
  have hp : p.Prime := Fact.out
  intro g hg
  obtain ⟨D, P', α, hD, hP', hg_eq⟩ :=
    (mem_oddLowerUnitriangularUnitary_iff_exists_block g.1).mp g.2
  have hg_sub : g = oddBlockElem m p f hD hP' := Subtype.ext hg_eq; subst hg_sub
  let U : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) := D - 1
  have hU_tri : ∀ i j : Fin m, i ≤ j → U i j = 0 := fun i j hij ↦ by
    simp only [U, Matrix.sub_apply]
    rcases lt_or_eq_of_le hij with hlt | rfl
    · rw [hD.1 hlt, Matrix.one_apply_ne (ne_of_lt hlt), sub_self]
    · rw [hD.2 i, Matrix.one_apply_eq, sub_self]
  have hD_eq : D = 1 + U := by simp [U]
  have hcomm_U : ∀ P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)),
      IsConjSkewPersymmetric p f P →
      U * P + P * flipTranspose (U.map (frobeniusConj p f)) +
        U * P * flipTranspose (U.map (frobeniusConj p f)) = 0 := by
    intro P hP
    have hP_conj : IsConjSkewPersymmetric p f
        (P - D * P * flipTranspose (D.map (frobeniusConj p f))) :=
      odd_isConjSkewPersymmetric_sub hP (odd_isConjSkewPersymmetric_conj hP)
    have hc := commutator_oddNormalAbelian_eq_commutator_complement hP hD hP' hP_conj
    change ⁅oddA0Elem hP, oddBlockElem m p f hD hP'⁆ = oddA0Elem hP_conj at hc
    rw [commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_centralizer_iff.mp hg (oddA0Elem hP) ⟨P, hP, rfl⟩),
      ← oddBlockElem_one] at hc
    have hDPD : P - D * P * flipTranspose (D.map (frobeniusConj p f)) = 0 :=
      (oddBlockElem_inj hc).2.1.symm
    rw [hD_eq, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
      flipTranspose_add, flipTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.add_mul] at hDPD
    calc U * P + P * flipTranspose (U.map (frobeniusConj p f)) +
          U * P * flipTranspose (U.map (frobeniusConj p f))
        = -(P - (P + U * P + (P * flipTranspose (U.map (frobeniusConj p f)) +
            U * P * flipTranspose (U.map (frobeniusConj p f))))) := by abel
      _ = 0 := by rw [hDPD, neg_zero]
  have hex_a : ∃ a : GaloisField p (f * 2), frobeniusConj p f a ≠ a := by
    classical
    by_contra hall; push Not at hall
    have hcard : Nat.card (GaloisField p (f * 2)) = (p ^ f) ^ 2 :=
      (GaloisField.card p (f * 2) (mul_ne_zero hf two_ne_zero)).trans (pow_mul p f 2)
    have hq : 1 < p ^ f := Nat.one_lt_pow hf hp.one_lt
    let _ := Fintype.ofFinite (GaloisField p (f * 2))
    have hroots : (Finset.univ : Finset (GaloisField p (f * 2))) ⊆
        (Polynomial.roots (Polynomial.X ^ (p ^ f) - Polynomial.X)).toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hq)]
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero, ← frobeniusConj_apply]; exact hall x
    have hle : Fintype.card (GaloisField p (f * 2)) ≤ p ^ f :=
      (Finset.card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' _).trans_eq (Polynomial.natDegree_X_pow_sub_X hq)))
    rw [← Nat.card_eq_fintype_card, hcard] at hle; nlinarith
  obtain ⟨a, ha⟩ := hex_a
  have hU_zero : U = 0 := by
    ext r s
    by_cases hr : r = ⟨m - 1, by omega⟩
    · subst hr
      have h1 := testMat_identity_eq_zero_implies hm hU_tri s 1
        (hcomm_U _ (skewPersymmTestMat_isConjSkewPersymmetric hm s 1)) ⟨m - 1, by omega⟩
      simp only [↓reduceIte, map_one, mul_one, one_mul] at h1
      have hfix : frobeniusConj p f (U ⟨m - 1, by omega⟩ s) = U ⟨m - 1, by omega⟩ s :=
        (sub_eq_zero.mp h1).symm
      have h2 := testMat_identity_eq_zero_implies hm hU_tri s a
        (hcomm_U _ (skewPersymmTestMat_isConjSkewPersymmetric hm s a)) ⟨m - 1, by omega⟩
      simp only [↓reduceIte, hfix] at h2
      have hmul : U ⟨m - 1, by omega⟩ s * (a - frobeniusConj p f a) = 0 := by
        linear_combination h2
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr ha.symm)
    · have h1 := testMat_identity_eq_zero_implies hm hU_tri s 1
        (hcomm_U _ (skewPersymmTestMat_isConjSkewPersymmetric hm s 1)) r
      simpa only [hr, ↓reduceIte, mul_one, sub_zero, Matrix.zero_apply] using h1
  have hD1 : D = 1 := by
    ext r s; have := congr_fun (congr_fun hU_zero r) s; simpa [U, sub_eq_zero] using this
  subst hD1; exact ⟨P', α, hP', rfl⟩

/-- **Theorem 3.8**: for $m \ge 2$ and $q = p^f$ ($f \ne 0$),
$$C_{\mathcal{S}}(\mathcal{A}) \le \mathcal{A}_0.$$ -/
theorem centralizer_oddNormalSubgroupA_le
    (hm : 2 ≤ m) (hf : f ≠ 0) :
    Subgroup.centralizer
      (oddNormalSubgroupA m p f : Set (oddLowerUnitriangularUnitary m p f)) ≤
      oddNormalAbelianSubgroupA0 m p f := by
  intro g hg
  have hgA : g ∈ oddNormalSubgroupA m p f :=
    centralizer_oddNormalAbelianSubgroupA0_le (by omega) hf
      (Subgroup.centralizer_le
        (SetLike.coe_subset_coe.mpr (oddNormalAbelianSubgroupA0_le_oddNormalSubgroupA m p f)) hg)
  obtain ⟨P, α, hP, rfl⟩ := hgA
  have hα_zero : α = 0 := by
    ext r j₀; fin_cases r; change α 0 j₀ = 0; by_contra hj₀
    have hex_i₀ : ∃ i₀ : Fin m, i₀ ≠ j₀ := by
      by_cases hj0 : j₀.1 = 0
      · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩; have := congrArg Fin.val h; simp [hj0] at this
      · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩; exact hj0 (congrArg Fin.val h).symm
    obtain ⟨i₀, hi₀⟩ := hex_i₀
    let α' : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2)) :=
      Matrix.of fun _ c ↦ if c = i₀ then 1 else 0
    obtain ⟨P', hP'⟩ := exists_isAlphaConjSkewPersymmetric m p f hf α'
    have hc := commutator_oddBlockElem_one hP hP' (isConjSkewPersymmetric_comm_term α α')
    rw [commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_centralizer_iff.mp hg
          (oddBlockElem m p f isLowerUnitriangular_one hP') ⟨P', α', hP', rfl⟩).symm,
      ← oddBlockElem_one] at hc
    have hentry := congr_fun (congr_fun (oddBlockElem_inj hc.symm).2.1 i₀.rev) j₀
    simp only [Matrix.zero_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Fin.sum_univ_one, α', Matrix.of_apply, ↓reduceIte,
      hi₀.symm, sub_zero, skewDiagMatrix_apply, Fin.rev_rev, mul_zero] at hentry
    have hsum1 : (∑ j : Fin m, (if j = i₀ then (1 : GaloisField p (f * 2)) else 0) *
        frobeniusConj p f (if j = i₀ then 1 else 0)) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum1, one_mul] at hentry
    exact hj₀ hentry
  subst hα_zero; exact ⟨P, (isAlphaConjSkewPersymmetric_zero_iff p f P).mp hP, rfl⟩

end Centralizer

/-! ### Transvection Subgroups and $\mathfrak{X}(\mathcal{S}) = \mathcal{S}$
($p \ge 5$, Theorem 3.9) -/

section OliverSubgroupOdd

/-- Predicate characterizing matrices in $\mathcal{N}_{ij}$ ($j < i < m$). -/
def IsOddLowerTransvectionMat {m : ℕ} {R : Type*} [Zero R] [One R] {i j : Fin m}
    (_hij : j < i) (D : Matrix (Fin m) (Fin m) R) : Prop :=
  IsLowerUnitriangular D ∧ ∀ a b : Fin m, a ≠ b → (a < i ∨ j < b) → D a b = 0

theorem isOddLowerTransvectionMat_one {m : ℕ} {R : Type*} [Zero R] [One R]
    {i j : Fin m} (hij : j < i) :
    IsOddLowerTransvectionMat hij (1 : Matrix (Fin m) (Fin m) R) :=
  ⟨isLowerUnitriangular_one, fun _ _ hab _ ↦ Matrix.one_apply_ne hab⟩

theorem IsOddLowerTransvectionMat.mul {m : ℕ} {R : Type*} [CommRing R]
    {i j : Fin m} {hij : j < i} {D₁ D₂ : Matrix (Fin m) (Fin m) R}
    (h₁ : IsOddLowerTransvectionMat hij D₁) (h₂ : IsOddLowerTransvectionMat hij D₂) :
    IsOddLowerTransvectionMat hij (D₁ * D₂) := by
  refine ⟨oddLowerUnitriangular_mul h₁.1 h₂.1, fun a b hab hcond ↦ ?_⟩
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hak : a = k
  · subst hak; rw [h₂.2 a b hab hcond, mul_zero]
  by_cases hkb : k = b
  · subst hkb; rw [h₁.2 a k hab hcond, zero_mul]
  by_cases h1 : a < i ∨ j < k
  · rw [h₁.2 a k hak h1, zero_mul]
  by_cases h2 : k < i ∨ j < b
  · rw [h₂.2 k b hkb h2, mul_zero]
  exfalso; omega

theorem IsOddLowerTransvectionMat.inv {m : ℕ} {R : Type*} [CommRing R]
    {i j : Fin m} {hij : j < i} {D : Matrix (Fin m) (Fin m) R}
    (hD : IsOddLowerTransvectionMat hij D) :
    IsOddLowerTransvectionMat hij D⁻¹ := by
  let U : Matrix (Fin m) (Fin m) R := D - 1
  have hU_supp : ∀ a b : Fin m, a < i ∨ j < b → U a b = 0 := fun a b hcond ↦ by
    by_cases hab : a = b
    · subst hab; simp [U, hD.1.2 a]
    · simp [U, Matrix.one_apply_ne hab, hD.2 a b hab hcond]
  have hUU : U * U = 0 := by
    ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : j < k
    · rw [hU_supp a k (Or.inr h1), zero_mul]
    · rw [hU_supp k b (Or.inl (lt_of_le_of_lt (not_lt.mp h1) hij)), mul_zero]
  have hD_inv : D⁻¹ = 1 - U := Matrix.inv_eq_right_inv (by
    rw [show D = 1 + U by simp [U], Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hUU, sub_zero, sub_add_cancel])
  refine ⟨oddLowerUnitriangular_inv hD.1, fun a b hab hcond ↦ ?_⟩
  rw [hD_inv]; simp [Matrix.one_apply_ne hab, hU_supp a b hcond]

theorem IsOddLowerTransvectionMat.conj {m : ℕ} {R : Type*} [CommRing R]
    {i j : Fin m} {hij : j < i} {D E : Matrix (Fin m) (Fin m) R}
    (hD : IsOddLowerTransvectionMat hij D) (hE : IsLowerUnitriangular E) :
    IsOddLowerTransvectionMat hij (E * D * E⁻¹) := by
  let U : Matrix (Fin m) (Fin m) R := D - 1
  have hU_supp : ∀ a b : Fin m, a < i ∨ j < b → U a b = 0 := fun a b hcond ↦ by
    by_cases hab : a = b
    · subst hab; simp [U, hD.1.2 a]
    · simp [U, Matrix.one_apply_ne hab, hD.2 a b hab hcond]
  have hconj_eq : E * D * E⁻¹ = 1 + E * U * E⁻¹ := by
    rw [show D = 1 + U by simp [U], Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv E hE.isUnit_det]
  refine ⟨oddLowerUnitriangular_mul (oddLowerUnitriangular_mul hE hD.1)
    (oddLowerUnitriangular_inv hE), fun a b hab hcond ↦ ?_⟩
  rw [hconj_eq, Matrix.add_apply, Matrix.one_apply_ne hab, zero_add, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hka : a < k
  · rw [hE.1 (show a < k from hka), zero_mul, zero_mul]
  by_cases hbl : l < b
  · rw [(oddLowerUnitriangular_inv hE).1 (show l < b from hbl), mul_zero]
  have hcond' : k < i ∨ j < l := by
    rcases hcond with ha | hb
    · exact Or.inl (lt_of_le_of_lt (not_lt.mp hka) ha)
    · exact Or.inr (lt_of_lt_of_le hb (not_lt.mp hbl))
  rw [hU_supp k l hcond', mul_zero, zero_mul]

/-- The normal subgroup $\widetilde{\mathcal{N}}_{ij} =
\{X_{D, P, \alpha} \mid D \in \mathcal{N}_{ij}\}$ of $\mathcal{S}_{2m+1}$ for $j < i < m$. -/
noncomputable def oddTransvectionSubgroup (m p f : ℕ) [Fact p.Prime]
    {i j : Fin m} (hij : j < i) :
    Subgroup (oddLowerUnitriangularUnitary m p f) where
  carrier := {g | ∃ (D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
    (α : Matrix (Fin 1) (Fin m) (GaloisField p (f * 2)))
    (hD : IsOddLowerTransvectionMat hij D) (hP : IsAlphaConjSkewPersymmetric p f α P),
    g = oddBlockElem m p f hD.1 hP}
  one_mem' := ⟨1, 0, 0, isOddLowerTransvectionMat_one hij,
    odd_isAlphaConjSkewPersymmetric_zero m p f, (oddBlockElem_one).symm⟩
  mul_mem' := by
    rintro _ _ ⟨D₁, P₁, α₁, hD₁, hP₁, rfl⟩ ⟨D₂, P₂, α₂, hD₂, hP₂, rfl⟩
    obtain ⟨P₃, α₃, hP₃, hmul⟩ := oddBlockElem_mul_exists hD₁.1 hP₁ hD₂.1 hP₂
    exact ⟨D₁ * D₂, P₃, α₃, hD₁.mul hD₂, hP₃, hmul⟩
  inv_mem' := by
    rintro _ ⟨D, P, α, hD, hP, rfl⟩
    obtain ⟨P₁, α₁, hP₁, hinv⟩ := oddBlockElem_inv_exists hD.1 hP
    exact ⟨D⁻¹, P₁, α₁, hD.inv, hP₁, hinv⟩

/-- Normality of $\widetilde{\mathcal{N}}_{ij}$ in $\mathcal{S}_{2m+1}$. -/
instance oddTransvectionSubgroup_normal (m p f : ℕ) [Fact p.Prime]
    {i j : Fin m} (hij : j < i) :
    (oddTransvectionSubgroup m p f hij).Normal where
  conj_mem := by
    rintro _ ⟨D, P, α, hD, hP, rfl⟩ g
    obtain ⟨E, P', α', hE, hP', hg⟩ :=
      (mem_oddLowerUnitriangularUnitary_iff_exists_block g.1).mp g.2
    have hg_eq : g = oddBlockElem m p f hE hP' := Subtype.ext hg; subst hg_eq
    obtain ⟨P₂, α₂, hP₂, hconj⟩ := oddBlockElem_conj_D_eq hD.1 hP hE hP'
    exact ⟨E * D * E⁻¹, P₂, α₂, hD.conj hE, hP₂, hconj⟩

/-- Generation of $\mathcal{S}_{2m+1}$ by $\widetilde{\mathcal{N}}_{ij}$ ($j < i < m$)
when $m \ge 2$. -/
theorem iSup_oddTransvectionSubgroup_eq_top {m : ℕ} (hm : 2 ≤ m) (p f : ℕ) [Fact p.Prime] :
    ⨆ (i : Fin m) (j : Fin m) (hij : j < i), oddTransvectionSubgroup m p f hij = ⊤ := by
  let N_sup := ⨆ (i : Fin m) (j : Fin m) (hij : j < i), oddTransvectionSubgroup m p f hij
  have hle_N : ∀ (i j : Fin m) (hij : j < i), oddTransvectionSubgroup m p f hij ≤ N_sup :=
    fun i j hij ↦ le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le hij le_rfl))
  have hA_le : oddNormalSubgroupA m p f ≤ N_sup := by
    rintro _ ⟨P, α, hP, rfl⟩
    have h10 : (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
    exact hle_N ⟨1, by omega⟩ ⟨0, by omega⟩ h10
      ⟨1, P, α, isOddLowerTransvectionMat_one h10, hP, rfl⟩
  have htransv_mem : ∀ (i j : Fin m) (hij : j < i) (c : GaloisField p (f * 2)),
      ∃ hT : IsLowerUnitriangular (Matrix.transvection i j c), oddDElem hT ∈ N_sup := by
    intro i j hij c
    have hT : IsOddLowerTransvectionMat hij (Matrix.transvection i j c) := by
      refine ⟨⟨fun a b (hab : a < b) ↦ ?_, fun a ↦ ?_⟩, fun a b hab hcond ↦ ?_⟩
      · simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hab),
          zero_add, Matrix.single_apply, ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩; exact absurd hij (lt_asymm hab)
      · simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq,
          Matrix.single_apply, add_eq_left, ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩; exact absurd hij (lt_irrefl _)
      · simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hab, zero_add,
          Matrix.single_apply, ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩; rcases hcond with hlt | hgt <;> exact absurd ‹_› (lt_irrefl _)
    exact ⟨hT.1, hle_N i j hij ⟨Matrix.transvection i j c, 0, 0, hT,
      odd_isAlphaConjSkewPersymmetric_zero m p f, rfl⟩⟩
  have hD_le : oddComplementSubgroupD m p f ≤ N_sup := by
    rintro _ ⟨D, hD, rfl⟩
    suffices hcol : ∀ (d : ℕ) (hd : d ≤ m)
        (E : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
        (hE : IsLowerUnitriangular E),
        (∀ a b : Fin m, b < a → b.1 < m - d → E a b = 0) → oddDElem hE ∈ N_sup from
      hcol m le_rfl D hD (fun _ _ _ h ↦ by simp at h)
    intro d; induction d with
    | zero =>
      intro _ E hE hzero
      have hE1 : E = 1 := by
        ext a b; rcases lt_trichotomy a b with hab | rfl | hba
        · rw [hE.1 hab, Matrix.one_apply_ne (ne_of_lt hab)]
        · rw [hE.2 a, Matrix.one_apply_eq]
        · rw [hzero a b hba (by simp [b.2]), Matrix.one_apply_ne (ne_of_gt hba)]
      subst hE1; rw [show oddDElem isLowerUnitriangular_one = 1 from oddBlockElem_one]
      exact N_sup.one_mem
    | succ d ih =>
      intro hd E hE hzero
      let k := m - (d + 1); let k₀ : Fin m := ⟨k, by omega⟩; have hk1 : k + 1 ≤ m := by omega
      suffices hrow : ∀ (s : ℕ) (hs : s ≤ m - (k + 1))
          (F : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
          (hF : IsLowerUnitriangular F),
          (∀ a b : Fin m, b < a → b.1 < k → F a b = 0) →
          (∀ a : Fin m, k < a.1 → k + s < a.1 → F a k₀ = 0) → oddDElem hF ∈ N_sup from
        hrow (m - (k + 1)) le_rfl E hE hzero (fun a _ ha ↦ by have := a.2; omega)
      intro s; induction s with
      | zero =>
        intro _ F hF hzeroF hrowF
        refine ih (by omega) F hF fun a b hba hb ↦ ?_
        by_cases hbk : b.1 < k
        · exact hzeroF a b hba hbk
        have hbeq : b = k₀ := Fin.ext (by dsimp [k₀]; omega); subst hbeq
        exact hrowF a (by dsimp [k] at *; omega) (by dsimp [k] at *; omega)
      | succ s ihs =>
        intro hs F hF hzeroF hrowF
        let r := k + s + 1; let r₀ : Fin m := ⟨r, by omega⟩
        have hk_lt_r : k₀ < r₀ := by simp [k₀, r₀, Fin.lt_def]; omega
        let c := -F r₀ k₀; obtain ⟨hT, hT_mem⟩ := htransv_mem r₀ k₀ hk_lt_r c
        let F' := Matrix.transvection r₀ k₀ c * F
        have hF'_entry : ∀ a b : Fin m, F' a b = if a = r₀ ∧ b = k₀ then 0 else F a b := by
          intro a b
          simp only [F', Matrix.transvection, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
            Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul, zero_mul]
          by_cases ha : a = r₀
          · subst ha; by_cases hb : b = k₀
            · subst hb; simp [c, hF.2 k₀]
            · rcases lt_or_gt_of_ne hb with hlt | hgt
              · simp [hb, hzeroF k₀ b hlt (by simp only [Fin.lt_def, k₀] at hlt; exact hlt)]
              · simp only [hb, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
                rw [hF.1 hgt, mul_zero, add_zero]
          · simp [ha, Ne.symm ha]
        have hX_F' := ihs (by omega) F' (oddLowerUnitriangular_mul hT hF)
          (fun a b hba hb ↦ by
            rw [hF'_entry]; by_cases h : a = r₀ ∧ b = k₀
            · simp [h]
            · simp [h, hzeroF a b hba hb])
          (fun a ha1 ha2 ↦ by
            rw [hF'_entry]; by_cases h : a = r₀ ∧ k₀ = k₀
            · simp [h]
            · have : a.1 ≠ k + s + 1 := fun heq ↦ h ⟨Fin.ext heq, rfl⟩
              simp [hrowF a ha1 (by omega)])
        have hmul_elem :
            oddDElem hT * oddDElem hF = oddDElem (oddLowerUnitriangular_mul hT hF) := by
          apply oddBlockElem_ext
          change oddBlockMat m p f (Matrix.transvection r₀ k₀ c) 0 0 * oddBlockMat m p f F 0 0 =
            oddBlockMat m p f (Matrix.transvection r₀ k₀ c * F) 0 0
          simpa only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero] using
            oddBlockMat_mul (m := m) (p := p) (f := f) (D := Matrix.transvection r₀ k₀ c)
              (D' := F) (P := 0) (P' := 0) (α := 0) (α' := 0) hT.isUnit_det hF.isUnit_det
        have hF_eq :
            oddDElem hF = (oddDElem hT)⁻¹ * oddDElem (oddLowerUnitriangular_mul hT hF) := by
          rw [← hmul_elem]; group
        rw [hF_eq]; exact N_sup.mul_mem (N_sup.inv_mem hT_mem) hX_F'
  have hcomp := (Subgroup.isComplement'_def.mp
    (oddNormalSubgroupA_isComplement'_oddComplementSubgroupD m p f)).2
  refine top_unique fun g _ ↦ ?_
  obtain ⟨⟨⟨a, ha⟩, ⟨d, hd⟩⟩, hgad⟩ := hcomp g; dsimp only at hgad; rw [← hgad]
  exact N_sup.mul_mem (hA_le ha) (hD_le hd)

/-- **Theorem 3.9 (3-step iterated commutator vanishing)**:
$$[\mathcal{A}_0, \widetilde{\mathcal{N}}_{ij}; 3] = 1$$
for every $j < i < m$. -/
theorem iterCommutator_oddNormalAbelianSubgroupA0_oddTransvectionSubgroup_three
    (m p f : ℕ) [Fact p.Prime] {i j : Fin m} (hij : j < i) :
    Subgroup.iterCommutator (oddNormalAbelianSubgroupA0 m p f)
      (oddTransvectionSubgroup m p f hij) 3 = ⊥ := by
  let K := GaloisField p (f * 2); let σ := frobeniusConj p f; let J := j.1 + 1
  let Φ (U P : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
    U * P + P * flipTranspose (U.map σ) + U * P * flipTranspose (U.map σ)
  have hU_rev : ∀ (U : Matrix (Fin m) (Fin m) K),
      (∀ a b : Fin m, a < i ∨ j < b → U a b = 0) →
      ∀ k b : Fin m, (m - J ≤ b.1 ∨ k.1 < m - J) → flipTranspose (U.map σ) k b = 0 :=
    fun U hU k b hcond ↦ by
      rw [flipTranspose_apply, Matrix.map_apply,
        hU b.rev k.rev (by simp only [Fin.lt_def, Fin.val_rev, J] at hij hcond ⊢; omega)]
      exact map_zero σ
  have hU_supp : ∀ (U : Matrix (Fin m) (Fin m) K),
      (∀ a b : Fin m, a < i ∨ j < b → U a b = 0) →
      ∀ a b : Fin m, (a.1 < J ∨ J ≤ b.1) → U a b = 0 := fun U hU a b hcond ↦
    hU a b (by simp only [Fin.lt_def, J] at hij hcond ⊢; omega)
  have hphi_entry : ∀ (U P : Matrix (Fin m) (Fin m) K) (a b : Fin m)
      (L R : Fin m → Prop),
      (∀ k, L k ∨ U a k = 0) → (∀ k, R k ∨ flipTranspose (U.map σ) k b = 0) →
      (∀ k, L k → P k b = 0) → (∀ k, R k → P a k = 0) →
      (∀ l k, L l → R k → P l k = 0) → Φ U P a b = 0 := by
    intro U P a b L R hUL hUR hPLb hPaR hPLR
    simp only [Φ, Matrix.add_apply, Matrix.mul_apply]
    have ht1 : ∑ k : Fin m, U a k * P k b = 0 := Finset.sum_eq_zero fun k _ ↦ by
      rcases hUL k with hL | hU0
      · rw [hPLb k hL, mul_zero]
      · rw [hU0, zero_mul]
    have ht2 : ∑ k : Fin m, P a k * flipTranspose (U.map σ) k b = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rcases hUR k with hR | hU0
        · rw [hPaR k hR, zero_mul]
        · rw [hU0, mul_zero]
    have ht3 : ∑ k : Fin m, (∑ l : Fin m, U a l * P l k) * flipTranspose (U.map σ) k b = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rcases hUR k with hR | hU0
        · rw [Finset.sum_eq_zero fun l _ ↦ by
            rcases hUL l with hL | hU0'
            · rw [hPLR l k hL hR, mul_zero]
            · rw [hU0', zero_mul], zero_mul]
        · rw [hU0, mul_zero]
    rw [ht1, ht2, ht3, add_zero, add_zero]
  have hUL_J : ∀ (U : Matrix (Fin m) (Fin m) K),
      (∀ a b : Fin m, a < i ∨ j < b → U a b = 0) →
      ∀ a k : Fin m, k.1 < J ∨ U a k = 0 := fun U hU a k ↦ by
    by_cases hk : k.1 < J
    · exact Or.inl hk
    · exact Or.inr (hU_supp U hU a k (Or.inr (by omega)))
  have hUR_J : ∀ (U : Matrix (Fin m) (Fin m) K),
      (∀ a b : Fin m, a < i ∨ j < b → U a b = 0) →
      ∀ k b : Fin m, m - J ≤ k.1 ∨ flipTranspose (U.map σ) k b = 0 := fun U hU k b ↦ by
    by_cases hk : m - J ≤ k.1
    · exact Or.inl hk
    · exact Or.inr (hU_rev U hU k b (Or.inr (by omega)))
  have hstep1 : ∀ (U P : Matrix (Fin m) (Fin m) K),
      (∀ a b : Fin m, a < i ∨ j < b → U a b = 0) →
      ∀ a b : Fin m, a.1 < J → m - J ≤ b.1 → Φ U P a b = 0 := fun U P hU a b ha hb ↦
    hphi_entry U P a b (fun _ ↦ False) (fun _ ↦ False)
      (fun k ↦ Or.inr (hU_supp U hU a k (Or.inl ha)))
      (fun k ↦ Or.inr (hU_rev U hU k b (Or.inl hb)))
      (fun _ h ↦ False.elim h) (fun _ h ↦ False.elim h) (fun _ _ h ↦ False.elim h)
  have hstep2 : ∀ (U P : Matrix (Fin m) (Fin m) K),
      (∀ a b : Fin m, a < i ∨ j < b → U a b = 0) →
      (∀ a b : Fin m, a.1 < J → m - J ≤ b.1 → P a b = 0) →
      ∀ a b : Fin m, (a.1 < J ∨ m - J ≤ b.1) → Φ U P a b = 0 := fun U P hU hP a b hab ↦
    hab.elim
      (fun ha ↦ hphi_entry U P a b (fun _ ↦ False) (fun k ↦ m - J ≤ k.1)
        (fun k ↦ Or.inr (hU_supp U hU a k (Or.inl ha))) (hUR_J U hU · b)
        (fun _ h ↦ False.elim h) (fun k hk ↦ hP a k ha hk) (fun _ _ h ↦ False.elim h))
      (fun hb ↦ hphi_entry U P a b (fun k ↦ k.1 < J) (fun _ ↦ False)
        (hUL_J U hU a) (fun k ↦ Or.inr (hU_rev U hU k b (Or.inl hb)))
        (fun k hk ↦ hP k b hk hb) (fun _ h ↦ False.elim h) (fun _ _ _ h ↦ False.elim h))
  have hstep3 : ∀ (U P : Matrix (Fin m) (Fin m) K),
      (∀ a b : Fin m, a < i ∨ j < b → U a b = 0) →
      (∀ a b : Fin m, (a.1 < J ∨ m - J ≤ b.1) → P a b = 0) →
      Φ U P = 0 := fun U P hU hP ↦ by
    ext a b
    exact hphi_entry U P a b (fun k ↦ k.1 < J) (fun k ↦ m - J ≤ k.1)
      (hUL_J U hU a) (hUR_J U hU · b)
      (fun k hk ↦ hP k b (Or.inl hk)) (fun k hk ↦ hP a k (Or.inr hk))
      (fun l k hl _ ↦ hP l k (Or.inl hl))
  have hcomm_phi : ∀ (P D P' : Matrix (Fin m) (Fin m) K) (α : Matrix (Fin 1) (Fin m) K)
      (hP : IsConjSkewPersymmetric p f P) (hD : IsOddLowerTransvectionMat hij D)
      (hP' : IsAlphaConjSkewPersymmetric p f α P'),
      ∃ hP_new : IsConjSkewPersymmetric p f (-Φ (D - 1) P),
        ⁅oddA0Elem hP, oddBlockElem m p f hD.1 hP'⁆ = oddA0Elem hP_new := by
    intro P D P' α hP hD hP'
    have heq : P - D * P * flipTranspose (D.map σ) = -Φ (D - 1) P := by
      have hD_eq : D = 1 + (D - 1) := by simp
      dsimp only [Φ]
      calc P - D * P * flipTranspose (D.map σ)
          = P - (1 + (D - 1)) * P * flipTranspose ((1 + (D - 1)).map σ) := by
              conv_lhs => rw [hD_eq]
        _ = P - (P + (D - 1) * P + (P * flipTranspose ((D - 1).map σ) +
              (D - 1) * P * flipTranspose ((D - 1).map σ))) := by
              rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
                flipTranspose_add, flipTranspose_one, Matrix.add_mul, Matrix.mul_add,
                Matrix.one_mul, Matrix.mul_one, Matrix.add_mul]
        _ = -((D - 1) * P + P * flipTranspose ((D - 1).map σ) +
              (D - 1) * P * flipTranspose ((D - 1).map σ)) := by abel
    have hP_conj : IsConjSkewPersymmetric p f (-Φ (D - 1) P) :=
      heq ▸ odd_isConjSkewPersymmetric_sub hP (odd_isConjSkewPersymmetric_conj hP)
    refine ⟨hP_conj, ?_⟩
    rw [oddA0Elem_def,
      commutator_oddNormalAbelian_eq_commutator_complement hP hD.1 hP' (heq.symm ▸ hP_conj)]
    apply oddBlockElem_ext
    rw [oddBlockElem_val_val, oddA0Elem_val_val, heq]
  have hU_of_hD : ∀ {D : Matrix (Fin m) (Fin m) K},
      IsOddLowerTransvectionMat hij D → ∀ a b : Fin m, a < i ∨ j < b → (D - 1) a b = 0 := by
    intro D hD a b hcond
    by_cases hab : a = b
    · subst hab; simp [hD.1.2 a]
    · simp [Matrix.sub_apply, Matrix.one_apply_ne hab, hD.2 a b hab hcond]
  let mkSub (pred : Matrix (Fin m) (Fin m) K → Prop)
      (h0 : pred 0) (hadd : ∀ P₁ P₂, pred P₁ → pred P₂ → pred (P₁ + P₂))
      (hneg : ∀ P₁, pred P₁ → pred (-P₁)) :
      Subgroup (oddLowerUnitriangularUnitary m p f) :=
    { carrier := {g | ∃ (P : Matrix (Fin m) (Fin m) K) (hP : IsConjSkewPersymmetric p f P),
        pred P ∧ g = oddA0Elem hP}
      one_mem' := ⟨0, odd_isConjSkewPersymmetric_zero m p f, h0, (oddBlockElem_one).symm⟩
      mul_mem' := by
        rintro _ _ ⟨P₁, hP₁, h1, rfl⟩ ⟨P₂, hP₂, h2, rfl⟩
        exact ⟨P₁ + P₂, odd_isConjSkewPersymmetric_add hP₁ hP₂, hadd P₁ P₂ h1 h2,
          oddA0Elem_mul hP₁ hP₂⟩
      inv_mem' := by
        rintro _ ⟨P₁, hP₁, h1, rfl⟩
        exact ⟨-P₁, odd_isConjSkewPersymmetric_neg hP₁, hneg P₁ h1, oddA0Elem_inv hP₁⟩ }
  let A₁ := mkSub (fun P ↦ ∀ a b : Fin m, a.1 < J → m - J ≤ b.1 → P a b = 0)
    (fun _ _ _ _ ↦ rfl) (fun _ _ h1 h2 a b ha hb ↦ by simp [h1 a b ha hb, h2 a b ha hb])
    (fun _ h1 a b ha hb ↦ by simp [h1 a b ha hb])
  let A₂ := mkSub (fun P ↦ ∀ a b : Fin m, (a.1 < J ∨ m - J ≤ b.1) → P a b = 0)
    (fun _ _ _ ↦ rfl) (fun _ _ h1 h2 a b hab ↦ by simp [h1 a b hab, h2 a b hab])
    (fun _ h1 a b hab ↦ by simp [h1 a b hab])
  have h1 : Subgroup.iterCommutator (oddNormalAbelianSubgroupA0 m p f)
      (oddTransvectionSubgroup m p f hij) 1 ≤ A₁ := by
    rw [Subgroup.iterCommutator_succ, Subgroup.iterCommutator_zero, Subgroup.commutator_le]
    rintro _ ⟨P, hP, rfl⟩ _ ⟨D, P', α, hD, hP', rfl⟩
    obtain ⟨hP_new, hc⟩ := hcomm_phi P D P' α hP hD hP'
    rw [hc]; exact ⟨-Φ (D - 1) P, hP_new, fun a b ha hb ↦ by
      simp [hstep1 (D - 1) P (hU_of_hD hD) a b ha hb], rfl⟩
  have h2 : Subgroup.iterCommutator (oddNormalAbelianSubgroupA0 m p f)
      (oddTransvectionSubgroup m p f hij) 2 ≤ A₂ := by
    rw [Subgroup.iterCommutator_succ]
    refine (Subgroup.commutator_mono_left h1).trans (Subgroup.commutator_le.mpr ?_)
    rintro _ ⟨P, hP, hP_supp, rfl⟩ _ ⟨D, P', α, hD, hP', rfl⟩
    obtain ⟨hP_new, hc⟩ := hcomm_phi P D P' α hP hD hP'
    rw [hc]; exact ⟨-Φ (D - 1) P, hP_new, fun a b hab ↦ by
      simp [hstep2 (D - 1) P (hU_of_hD hD) hP_supp a b hab], rfl⟩
  rw [Subgroup.iterCommutator_succ]
  refine le_bot_iff.mp ((Subgroup.commutator_mono_left h2).trans (Subgroup.commutator_le.mpr ?_))
  rintro _ ⟨P, hP, hP_supp, rfl⟩ _ ⟨D, P', α, hD, hP', rfl⟩
  obtain ⟨hP_new, hc⟩ := hcomm_phi P D P' α hP hD hP'
  rw [hc, Subgroup.mem_bot]
  have hzero : -Φ (D - 1) P = 0 := by rw [hstep3 (D - 1) P (hU_of_hD hD) hP_supp, neg_zero]
  exact oddBlockElem_ext (by simp [hzero])

private theorem iterCommutator_eq_bot_of_le {G : Type*} [Group G] (A B : Subgroup G)
    {k n : ℕ} (hk : Subgroup.iterCommutator A B k = ⊥) (hkn : k ≤ n) :
    Subgroup.iterCommutator A B n = ⊥ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkn
  revert hkn; induction r with
  | zero => intro _; simpa using hk
  | succ r ih =>
    intro hkn; rw [← Nat.add_assoc, Subgroup.iterCommutator_succ, ih (by omega),
      Subgroup.commutator_bot_left]

/-- **Theorem 3.9 (Oliver subgroup of $\mathcal{S}_{2m+1}$)**: for $p \ge 5$ and $q = p^f$
($f \ne 0$),
$$\mathfrak{X}(\mathcal{S}_{2m+1}) = \mathcal{S}_{2m+1}.$$ -/
theorem oliverSubgroup_oddLowerUnitriangularUnitary_eq_top (m p f : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hf : f ≠ 0) :
    Subgroup.oliverSubgroup p (oddLowerUnitriangularUnitary m p f) = ⊤ := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hfin : Finite (oddLowerUnitriangularUnitary m p f) := Subtype.finite
  have hpg : IsPGroup p (oddLowerUnitriangularUnitary m p f) :=
    isPGroup_oddLowerUnitriangularUnitary m p f
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · have hsub : Subsingleton (oddLowerUnitriangularUnitary 0 p f) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨D₁, P₁, α₁, hD₁, hP₁, ha⟩ :=
        (mem_oddLowerUnitriangularUnitary_iff_exists_block a.1).mp a.2
      obtain ⟨D₂, P₂, α₂, hD₂, hP₂, hb⟩ :=
        (mem_oddLowerUnitriangularUnitary_iff_exists_block b.1).mp b.2
      have h1 : a = oddBlockElem 0 p f hD₁ hP₁ := Subtype.ext ha
      have h2 : b = oddBlockElem 0 p f hD₂ hP₂ := Subtype.ext hb
      rw [h1, h2]; congr 1 <;> exact Subsingleton.elim _ _
    have hcomm : IsMulCommutative (oddLowerUnitriangularUnitary 0 p f) :=
      ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
    exact top_unique (Subgroup.le_oliverSubgroup_of_normal_isMulCommutative hp_odd ⊤ inferInstance)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm1) with h1 | hm2
    · subst h1
      let S1 := oddLowerUnitriangularUnitary 1 p f
      have hpg1 : IsPGroup p S1 := isPGroup_oddLowerUnitriangularUnitary 1 p f
      have hA_top : oddNormalSubgroupA 1 p f = ⊤ := by
        refine top_unique fun g _ ↦ ?_
        obtain ⟨D, P, α, hD, hP, hg⟩ :=
          (mem_oddLowerUnitriangularUnitary_iff_exists_block g.1).mp g.2
        have hD1 : D = 1 := by ext i j; fin_cases i; fin_cases j; exact hD.2 0
        subst hD1; exact ⟨P, α, hP, Subtype.ext hg⟩
      have htopA : (⊤ : Subgroup S1) ≤ oddNormalSubgroupA 1 p f := le_of_eq hA_top.symm
      let K := (Subgroup.oliverSubgroup p S1 ⊓
        Subgroup.centralizer (Subgroup.oliverSubgroup p S1 : Set S1)).ohm p 1
      have hK1 :
          Subgroup.iterCommutator K (⊤ : Subgroup S1) 1 ≤ oddNormalAbelianSubgroupA0 1 p f := by
        rw [Subgroup.iterCommutator_succ, Subgroup.iterCommutator_zero]
        exact (Subgroup.commutator_mono (le_top.trans htopA) htopA).trans
          (commutator_oddNormalSubgroupA_le 1 p f)
      have hK2 : Subgroup.iterCommutator K (⊤ : Subgroup S1) 2 = ⊥ := by
        rw [Subgroup.iterCommutator_succ]
        exact le_bot_iff.mp ((Subgroup.commutator_mono_left hK1).trans
          ((Subgroup.commutator_mono_right htopA).trans
            (commutator_oddNormalAbelianSubgroupA0_oddNormalSubgroupA 1 p f).le))
      exact top_unique (Subgroup.le_oliverSubgroup_of_iterCommutator_ohm_eq_bot hp_odd hpg1
        (iterCommutator_eq_bot_of_le K (⊤ : Subgroup S1) hK2 (by omega)))
    · let S := oddLowerUnitriangularUnitary m p f
      let X := Subgroup.oliverSubgroup p S
      let K := (X ⊓ Subgroup.centralizer (X : Set S)).ohm p 1
      have hA0_le : oddNormalAbelianSubgroupA0 m p f ≤ X :=
        Subgroup.le_oliverSubgroup_of_normal_isMulCommutative hp_odd
          (oddNormalAbelianSubgroupA0 m p f) inferInstance
      have hKA1 : Subgroup.iterCommutator K (oddNormalSubgroupA m p f) 1 ≤
          oddNormalSubgroupA m p f := by
        rw [Subgroup.iterCommutator_succ, Subgroup.iterCommutator_zero]
        exact Subgroup.commutator_le_right (H₁ := K) (H₂ := oddNormalSubgroupA m p f)
      have hKA2 : Subgroup.iterCommutator K (oddNormalSubgroupA m p f) 2 ≤
          oddNormalAbelianSubgroupA0 m p f := by
        rw [Subgroup.iterCommutator_succ]
        exact (Subgroup.commutator_mono_left hKA1).trans (commutator_oddNormalSubgroupA_le m p f)
      have hKA3 : Subgroup.iterCommutator K (oddNormalSubgroupA m p f) 3 = ⊥ := by
        rw [Subgroup.iterCommutator_succ]
        exact le_bot_iff.mp ((Subgroup.commutator_mono_left hKA2).trans
          (commutator_oddNormalAbelianSubgroupA0_oddNormalSubgroupA m p f).le)
      have hA_le : oddNormalSubgroupA m p f ≤ X :=
        Subgroup.le_oliverSubgroup_of_iterCommutator_ohm_eq_bot hp_odd hpg
          (iterCommutator_eq_bot_of_le K (oddNormalSubgroupA m p f) hKA3 (by omega))
      have hK_le_A0 : K ≤ oddNormalAbelianSubgroupA0 m p f :=
        (Subgroup.ohm_le_self.trans inf_le_right).trans
          ((Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hA_le)).trans
            (centralizer_oddNormalSubgroupA_le hm2 hf))
      have hN_le : ∀ (i j : Fin m) (hij : j < i), oddTransvectionSubgroup m p f hij ≤ X := by
        intro i j hij
        have hKN3 : Subgroup.iterCommutator K (oddTransvectionSubgroup m p f hij) 3 = ⊥ :=
          le_bot_iff.mp ((Subgroup.iterCommutator_mono hK_le_A0 le_rfl 3).trans
            (iterCommutator_oddNormalAbelianSubgroupA0_oddTransvectionSubgroup_three
              m p f hij).le)
        exact Subgroup.le_oliverSubgroup_of_iterCommutator_ohm_eq_bot hp_odd hpg
          (iterCommutator_eq_bot_of_le K (oddTransvectionSubgroup m p f hij) hKN3 (by omega))
      have hsup_le :
          (⨆ (i : Fin m) (j : Fin m) (hij : j < i), oddTransvectionSubgroup m p f hij) ≤ X :=
        iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦ hN_le i j hij
      rw [iSup_oddTransvectionSubgroup_eq_top hm2 p f] at hsup_le
      exact top_unique hsup_le

/-- **Theorem 3.9 (Oliver's conjecture for $\mathcal{S}_{2m+1}$)**: for $p \ge 5$ and $q = p^f$
($f \ne 0$), $J(\mathcal{S}_{2m+1}) \le \mathfrak{X}(\mathcal{S}_{2m+1})$. -/
theorem thompsonSubgroup_le_oliverSubgroup_oddLowerUnitriangularUnitary (m p f : ℕ)
    [Fact p.Prime] (hp5 : 5 ≤ p) (hf : f ≠ 0) :
    Subgroup.thompsonSubgroup p (oddLowerUnitriangularUnitary m p f) ≤
      Subgroup.oliverSubgroup p (oddLowerUnitriangularUnitary m p f) := by
  rw [oliverSubgroup_oddLowerUnitriangularUnitary_eq_top m p f hp5 hf]; exact le_top

/-- **Theorem 3.9 (Oliver's conjecture for Sylow $p$-subgroups of $\mathrm{U}_{2m+1}$)**: for
$p \ge 5$ and $q = p^f$ ($f \ne 0$), any Sylow $p$-subgroup $S$ of $\mathrm{U}_{2m+1}(\mathbb{F}_q)$
satisfies $J(S) \le \mathfrak{X}(S)$. -/
theorem thompsonSubgroup_le_oliverSubgroup_oddUnitary_sylow (m p f : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hf : f ≠ 0)
    (S : Sylow p (Matrix.unitaryGroup (Fin (2 * m + 1)) (GaloisField p (f * 2)))) :
    Subgroup.thompsonSubgroup p S ≤ Subgroup.oliverSubgroup p S := by
  obtain ⟨e⟩ := nonempty_oddLowerUnitriangularUnitary_mulEquiv_sylow m p f hf S
  have hol : Subgroup.oliverSubgroup p S = ⊤ := by
    rw [← Subgroup.map_equiv_oliverSubgroup p e,
      oliverSubgroup_oddLowerUnitriangularUnitary_eq_top m p f hp5 hf,
      Subgroup.map_top_of_surjective _ e.surjective]
  rw [hol]; exact le_top

end OliverSubgroupOdd

end Papers.arxiv_2412_02195
end
