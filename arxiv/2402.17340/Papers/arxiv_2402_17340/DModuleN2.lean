module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyuki Ochiai, "A D-module approach to
   invariant distributions with finitely many orbits", arXiv:2402.17340 (v1),
   https://arxiv.org/abs/2402.17340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Basic
public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Graded
public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Inequality
public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Basic
public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.CharacteristicRadical
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Basic
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.FiniteLength
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Multiplicity
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis
import PaperLib.RingTheory.WeylAlgebra.Simplicity
import PaperLib.RingTheory.WeylAlgebra.UniversalPBW
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Coordinate-Subspace and Quotient $\mathcal{D}$-Modules for $n = 2$

Formalization of the algebraic $\mathcal{D}$-module constructions and structural theorems in
Section 2.4 of Hiroyuki Ochiai, *A D-module approach to invariant distributions with finitely
many orbits* (`arXiv:2402.17340v1`), under standard Lean axioms:

- On $\mathcal{D} = \mathbb{C}[z_1, \dots, z_4, \partial_1, \dots, \partial_4]$
  (`WeylAlgebra ℂ (Fin 4)`), the coordinate-subspace left $\mathcal{D}$-module
  $\mathcal{B}_{Y|X} = \mathcal{D} / (\mathcal{D}\partial_1 + \mathcal{D}z_2 +
  \mathcal{D}\partial_3 + \mathcal{D}z_4)$ for $Y = \{z_2 = z_4 = 0\}$, its canonical generator
  $\delta(z_2, z_4)$, and the partial algebraic Fourier automorphism `partialFourier24`.
- Simplicity, holonomicity, Hilbert–Bernstein polynomial `Polynomial.preHilbertPoly ℚ 4 0`,
  multiplicity $1$, and exact conormal characteristic ideal
  $\langle \zeta_1, z_2, \zeta_3, z_4 \rangle$ of $\mathcal{B}_{Y|X}$.
- The sections $T_l = (z_1 \partial_2)^l \delta(z_2, z_4) \in \mathcal{B}_{Y|X}$ and exact
  determination of their annihilator left ideals $\mathcal{I}_{1l}$ (`annihilator_sectionTlN2`).
- The $\mathcal{D}$-modules $\mathcal{M}_{1l} = \mathcal{D}/\mathcal{I}_{1l}$ and
  $\mathcal{M}_3 = \mathcal{D}/\mathcal{I}_3$: the isomorphism
  $\mathcal{M}_{1l} \simeq \mathcal{B}_{Y|X}$ (`moduleM1N2EquivBYX`), surjectivity of
  $\mathcal{M}_3 \to \mathcal{M}_{1l}$, Lagrange-interpolation surjectivity of
  $\mathcal{M}_3 \to \bigoplus_{l=0}^L \mathcal{M}_{1l}$ (`surjective_quotientMapM3ToDirectSum`),
  and non-holonomicity of $\mathcal{M}_3$ (`not_isHolonomic_moduleM3N2`).

## Main declarations

- `Papers.arxiv_2402_17340.idealJYXN2`, `Papers.arxiv_2402_17340.moduleBYXN2`,
  `Papers.arxiv_2402_17340.delta24`, `Papers.arxiv_2402_17340.partialFourier24`.
- `Papers.arxiv_2402_17340.instIsSimpleModuleBYXN2`,
  `Papers.arxiv_2402_17340.isHolonomic_moduleBYXN2`,
  `Papers.arxiv_2402_17340.hasHilbertBernsteinPoly_moduleBYXN2`,
  `Papers.arxiv_2402_17340.bernsteinMultiplicity_moduleBYXN2`,
  `Papers.arxiv_2402_17340.characteristicRadical_moduleBYXN2`.
- `Papers.arxiv_2402_17340.sectionTlN2`, `Papers.arxiv_2402_17340.idealI1N2`,
  `Papers.arxiv_2402_17340.annihilator_sectionTlN2`,
  `Papers.arxiv_2402_17340.ker_toSpanSingleton_sectionTlN2`.
- `Papers.arxiv_2402_17340.idealI3N2`, `Papers.arxiv_2402_17340.moduleM1N2`,
  `Papers.arxiv_2402_17340.moduleM3N2`, `Papers.arxiv_2402_17340.moduleM1N2EquivBYX`,
  `Papers.arxiv_2402_17340.instIsSimpleModuleM1N2`,
  `Papers.arxiv_2402_17340.isHolonomic_moduleM1N2`,
  `Papers.arxiv_2402_17340.idealI3N2_le_idealI1N2`,
  `Papers.arxiv_2402_17340.surjective_quotientMap_M3_to_M1`,
  `Papers.arxiv_2402_17340.quotientMapM3ToDirectSum`,
  `Papers.arxiv_2402_17340.surjective_quotientMapM3ToDirectSum`,
  `Papers.arxiv_2402_17340.not_isHolonomic_moduleM3N2`.

## Source correspondence

- `main.tex` (§2.4, lines 406–515; `\label{lemma:isom}`).

## Formalization Notes

None.
-/

public section

open scoped Polynomial DirectSum

namespace Papers.arxiv_2402_17340

/-! ### Coordinate-subspace $\mathcal{D}$-module $\mathcal{B}_{Y|X}$ and partial Fourier -/

/-- Left ideal $\mathcal{D}\partial_1 + \mathcal{D}z_2 + \mathcal{D}\partial_3 + \mathcal{D}z_4$
in $\mathcal{D} = A_4(\mathbb{C})$ defining $\mathcal{B}_{Y|X}$ for $Y = \{z_2 = z_4 = 0\}$. -/
noncomputable def idealJYXN2 : Submodule (WeylAlgebra ℂ (Fin 4)) (WeylAlgebra ℂ (Fin 4)) :=
  Submodule.span (WeylAlgebra ℂ (Fin 4))
    {WeylAlgebra.D ℂ 0, WeylAlgebra.X ℂ 1, WeylAlgebra.D ℂ 2, WeylAlgebra.X ℂ 3}

/-- Unfolding of `idealJYXN2` as the left span of `D 0, X 1, D 2, X 3`. -/
theorem idealJYXN2_def :
    idealJYXN2 = Submodule.span (WeylAlgebra ℂ (Fin 4))
      {WeylAlgebra.D ℂ 0, WeylAlgebra.X ℂ 1, WeylAlgebra.D ℂ 2, WeylAlgebra.X ℂ 3} := by
  rfl

/-- Left $\mathcal{D}$-module $\mathcal{B}_{Y|X} = \mathcal{D} / (\mathcal{D}\partial_1 +
\mathcal{D}z_2 + \mathcal{D}\partial_3 + \mathcal{D}z_4)$ along $Y = \{z_2 = z_4 = 0\}$. -/
abbrev moduleBYXN2 : Type :=
  WeylAlgebra ℂ (Fin 4) ⧸ idealJYXN2

/-- Canonical generator $\delta(z_2, z_4) = [1] \in \mathcal{B}_{Y|X}$. -/
noncomputable def delta24 : moduleBYXN2 :=
  Submodule.Quotient.mk 1

/-- Unfolding of `delta24` as the quotient class of `1`. -/
theorem delta24_def : delta24 = (Submodule.Quotient.mk 1 : moduleBYXN2) := by
  rfl

private noncomputable def pf24X (i : Fin 4) : WeylAlgebra ℂ (Fin 4) :=
  if i = 1 ∨ i = 3 then WeylAlgebra.D ℂ i else WeylAlgebra.X ℂ i

private noncomputable def pf24D (i : Fin 4) : WeylAlgebra ℂ (Fin 4) :=
  if i = 1 ∨ i = 3 then -WeylAlgebra.X ℂ i else WeylAlgebra.D ℂ i

private lemma isWeylPair_pf24 : IsWeylPair pf24X pf24D :=
  ⟨fun i j ↦ by
    dsimp only [pf24X]
    by_cases hi : i = 1 ∨ i = 3 <;> by_cases hj : j = 1 ∨ j = 3 <;> simp only [hi, hj, ↓reduceIte]
    · exact WeylAlgebra.D_mul_D i j
    · exact WeylAlgebra.D_mul_X_of_ne (by rintro rfl; contradiction : i ≠ j)
    · exact (WeylAlgebra.D_mul_X_of_ne (by rintro rfl; contradiction : j ≠ i)).symm
    · exact WeylAlgebra.X_mul_X i j,
   fun i j ↦ by
    dsimp only [pf24D]
    by_cases hi : i = 1 ∨ i = 3 <;> by_cases hj : j = 1 ∨ j = 3 <;> simp only [hi, hj, ↓reduceIte]
    · simp only [neg_mul_neg, WeylAlgebra.X_mul_X]
    · have hne : j ≠ i := by rintro rfl; contradiction
      simp only [neg_mul, mul_neg, (WeylAlgebra.D_mul_X_of_ne hne).symm]
    · have hne : i ≠ j := by rintro rfl; contradiction
      simp only [mul_neg, neg_mul, WeylAlgebra.D_mul_X_of_ne hne]
    · exact WeylAlgebra.D_mul_D i j,
   fun {i j} hij ↦ by
    dsimp only [pf24X, pf24D]
    by_cases hi : i = 1 ∨ i = 3 <;> by_cases hj : j = 1 ∨ j = 3 <;> simp only [hi, hj, ↓reduceIte]
    · simp only [mul_neg, neg_mul, (WeylAlgebra.D_mul_X_of_ne hij.symm).symm]
    · simp only [neg_mul, mul_neg, WeylAlgebra.X_mul_X]
    · exact WeylAlgebra.D_mul_D i j
    · exact WeylAlgebra.D_mul_X_of_ne hij,
   fun i ↦ by
    dsimp only [pf24X, pf24D]
    by_cases hi : i = 1 ∨ i = 3 <;> simp only [hi, ↓reduceIte]
    · rw [mul_neg, neg_mul, WeylAlgebra.D_mul_X_self]; abel
    · exact WeylAlgebra.D_mul_X_self i⟩

private noncomputable def pfHom24 : WeylAlgebra ℂ (Fin 4) →ₐ[ℂ] WeylAlgebra ℂ (Fin 4) :=
  WeylAlgebra.lift ℂ ⟨(pf24X, pf24D), isWeylPair_pf24⟩

private noncomputable def pfInvHom24 : WeylAlgebra ℂ (Fin 4) →ₐ[ℂ] WeylAlgebra ℂ (Fin 4) :=
  (pfHom24.comp pfHom24).comp pfHom24

private lemma pfHom24_comp_inv : pfHom24.comp pfInvHom24 = AlgHom.id ℂ _ :=
  WeylAlgebra.algHom_ext
    (fun i ↦ by dsimp [pfInvHom24, pfHom24]; rw [WeylAlgebra.lift_X]; dsimp [pf24X]
                split_ifs with h <;> simp [pf24X, pf24D, h])
    (fun i ↦ by dsimp [pfInvHom24, pfHom24]; rw [WeylAlgebra.lift_D]; dsimp [pf24D]
                split_ifs with h <;> simp [pf24X, pf24D, h])

private lemma pfInvHom24_comp_hom : pfInvHom24.comp pfHom24 = AlgHom.id ℂ _ :=
  WeylAlgebra.algHom_ext
    (fun i ↦ by dsimp [pfInvHom24, pfHom24]; rw [WeylAlgebra.lift_X]; dsimp [pf24X]
                split_ifs with h <;> simp [pf24X, pf24D, h])
    (fun i ↦ by dsimp [pfInvHom24, pfHom24]; rw [WeylAlgebra.lift_D]; dsimp [pf24D]
                split_ifs with h <;> simp [pf24X, pf24D, h])

/-- Partial algebraic Fourier automorphism of `WeylAlgebra ℂ (Fin 4)` in coordinates
$z_2, z_4$ (0-indexed `1, 3`), sending $z_2 \mapsto \partial_2$, $\partial_2 \mapsto -z_2$,
$z_4 \mapsto \partial_4$, $\partial_4 \mapsto -z_4$, fixing $z_1, \partial_1, z_3, \partial_3$. -/
noncomputable def partialFourier24 : WeylAlgebra ℂ (Fin 4) ≃ₐ[ℂ] WeylAlgebra ℂ (Fin 4) :=
  AlgEquiv.ofAlgHom pfHom24 pfInvHom24 pfHom24_comp_inv pfInvHom24_comp_hom

@[simp]
theorem partialFourier24_X (i : Fin 4) :
    partialFourier24 (WeylAlgebra.X ℂ i) =
      if i = 1 ∨ i = 3 then WeylAlgebra.D ℂ i else WeylAlgebra.X ℂ i := by
  change pfHom24 (WeylAlgebra.X ℂ i) = _; simp [pfHom24, pf24X]

@[simp]
theorem partialFourier24_D (i : Fin 4) :
    partialFourier24 (WeylAlgebra.D ℂ i) =
      if i = 1 ∨ i = 3 then -WeylAlgebra.X ℂ i else WeylAlgebra.D ℂ i := by
  change pfHom24 (WeylAlgebra.D ℂ i) = _; simp [pfHom24, pf24D]

@[simp]
theorem partialFourier24_symm_X (i : Fin 4) :
    partialFourier24.symm (WeylAlgebra.X ℂ i) =
      if i = 1 ∨ i = 3 then -WeylAlgebra.D ℂ i else WeylAlgebra.X ℂ i := by
  change pfInvHom24 (WeylAlgebra.X ℂ i) = _
  dsimp [pfInvHom24, pfHom24]; rw [WeylAlgebra.lift_X]; dsimp [pf24X]
  split_ifs with h <;> simp [pf24X, pf24D, h]

@[simp]
theorem partialFourier24_symm_D (i : Fin 4) :
    partialFourier24.symm (WeylAlgebra.D ℂ i) =
      if i = 1 ∨ i = 3 then WeylAlgebra.X ℂ i else WeylAlgebra.D ℂ i := by
  change pfInvHom24 (WeylAlgebra.D ℂ i) = _
  dsimp [pfInvHom24, pfHom24]; rw [WeylAlgebra.lift_D]; dsimp [pf24D]
  split_ifs with h <;> simp [pf24X, pf24D, h]

private lemma algHom_mem_bernsteinFiltration
    (φ : WeylAlgebra ℂ (Fin 4) →ₐ[ℂ] WeylAlgebra ℂ (Fin 4))
    (hX : ∀ i : Fin 4, φ (WeylAlgebra.X ℂ i) ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) 1)
    (hD : ∀ i : Fin 4, φ (WeylAlgebra.D ℂ i) ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) 1)
    (m : ℕ) {P : WeylAlgebra ℂ (Fin 4)}
    (hP : P ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) m) :
    φ P ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) m := by
  rw [WeylAlgebra.bernsteinFiltration_eq_pow_generators] at hP
  induction m generalizing P with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hP
    rcases hP with ⟨r, rfl⟩
    rw [AlgHom.commutes]
    exact Algebra.Filtration.algebraMap_mem_step (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) r 0
  | succ m ih =>
    rw [pow_succ'] at hP
    refine Submodule.mul_induction_on hP
      (C := fun u ↦ φ u ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) (m + 1))
      (fun g hg b hb ↦ ?_)
      (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    have hg1 : φ g ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) 1 := by
      rcases Submodule.mem_sup.mp hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
      rcases Submodule.mem_one.mp hg₁ with ⟨r, rfl⟩
      rw [map_add, AlgHom.commutes]
      refine add_mem (Algebra.Filtration.algebraMap_mem_step
        (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) r 1) ?_
      refine Submodule.span_induction
        (p := fun u _ ↦ φ u ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) 1) ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
        (fun c _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hg₂
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hX i
      · exact hD i
    rw [map_mul, Nat.add_comm m 1]
    exact SetLike.mul_mem_graded hg1 (ih hb)

/-- The partial Fourier automorphism `partialFourier24` preserves every step of the Bernstein
filtration on `WeylAlgebra ℂ (Fin 4)`. -/
theorem partialFourier24_mem_bernsteinFiltration_iff (m : ℕ) (P : WeylAlgebra ℂ (Fin 4)) :
    partialFourier24 P ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) m ↔
      P ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) m := by
  have h1 : ∀ Q ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) m,
      partialFourier24 Q ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) m :=
    fun _ hQ ↦ algHom_mem_bernsteinFiltration partialFourier24.toAlgHom
      (fun i ↦ by fin_cases i <;> simp [WeylAlgebra.X_mem_bernsteinFiltration_one,
        WeylAlgebra.D_mem_bernsteinFiltration_one])
      (fun i ↦ by fin_cases i <;> simp [WeylAlgebra.X_mem_bernsteinFiltration_one,
        WeylAlgebra.D_mem_bernsteinFiltration_one]) m hQ
  have h2 : ∀ Q ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) m,
      partialFourier24.symm Q ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) m :=
    fun _ hQ ↦ algHom_mem_bernsteinFiltration partialFourier24.symm.toAlgHom
      (fun i ↦ by fin_cases i <;> simp [WeylAlgebra.X_mem_bernsteinFiltration_one,
        WeylAlgebra.D_mem_bernsteinFiltration_one])
      (fun i ↦ by fin_cases i <;> simp [WeylAlgebra.X_mem_bernsteinFiltration_one,
        WeylAlgebra.D_mem_bernsteinFiltration_one]) m hQ
  exact ⟨fun h ↦ partialFourier24.symm_apply_apply P ▸ h2 _ h, h1 P⟩

private noncomputable def idealAllD4 :
    Submodule (WeylAlgebra ℂ (Fin 4)) (WeylAlgebra ℂ (Fin 4)) :=
  Submodule.span (WeylAlgebra ℂ (Fin 4)) (Set.range (WeylAlgebra.D ℂ))

private lemma DMonomial_mem_idealAllD4_of_ne_zero {β : Fin 4 →₀ ℕ} (hβ : β ≠ 0) :
    WeylAlgebra.DMonomial ℂ β ∈ idealAllD4 := by
  have hex : ∃ i : Fin 4, β i ≠ 0 := by
    by_contra hall; push Not at hall; exact hβ (Finsupp.ext hall)
  rcases hex with ⟨i, hi⟩
  have hle : Finsupp.single i 1 ≤ β := fun j ↦ by
    by_cases hij : j = i
    · subst hij; simp; omega
    · simp [Finsupp.single_eq_of_ne hij]
  have hsplit : β = (β - Finsupp.single i 1) + Finsupp.single i 1 :=
    (tsub_add_cancel_of_le hle).symm
  rw [hsplit, WeylAlgebra.DMonomial_add, WeylAlgebra.DMonomial_single_one]
  exact idealAllD4.smul_mem (WeylAlgebra.DMonomial ℂ (β - Finsupp.single i 1))
    (Submodule.subset_span ⟨i, rfl⟩)

private lemma idealAllD4_smul_one {Q : WeylAlgebra ℂ (Fin 4)} (hQ : Q ∈ idealAllD4) :
    Q • (1 : MvPolynomial (Fin 4) ℂ) = 0 := by
  refine Submodule.span_induction (p := fun u _ ↦ u • (1 : MvPolynomial (Fin 4) ℂ) = 0)
    ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [add_smul, hx, hy, add_zero])
    (fun a _ _ hx ↦ by rw [smul_eq_mul, mul_smul, hx, smul_zero]) hQ
  rintro _ ⟨i, rfl⟩
  simp

private lemma exists_sub_ofMvPolynomialX_mem_idealAllD4 (P : WeylAlgebra ℂ (Fin 4)) :
    P - WeylAlgebra.ofMvPolynomialX ℂ (Fin 4)
      (P • (1 : MvPolynomial (Fin 4) ℂ)) ∈ idealAllD4 := by
  obtain ⟨c, rfl⟩ := WeylAlgebra.pbwLinearMap_surjective ℂ (Fin 4) P
  have hc : c = MvPolynomial.C (c.coeff 0) +
      ∑ β ∈ c.support.erase 0, MvPolynomial.monomial β (c.coeff β) := by
    conv_lhs => rw [c.as_sum]
    by_cases h0 : (0 : Fin 4 →₀ ℕ) ∈ c.support
    · rw [← Finset.add_sum_erase _ _ h0, MvPolynomial.monomial_zero']
    · rw [MvPolynomial.notMem_support_iff.mp h0, map_zero, zero_add,
        Finset.erase_eq_of_notMem h0]
  have hdecomp : WeylAlgebra.pbwLinearMap ℂ (Fin 4) c =
      WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) (c.coeff 0) +
        ∑ β ∈ c.support.erase 0,
          WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) (c.coeff β) * WeylAlgebra.DMonomial ℂ β := by
    conv_lhs => rw [hc]
    rw [map_add, WeylAlgebra.pbwLinearMap_C, map_sum]
    simp only [WeylAlgebra.pbwLinearMap_monomial]
  set R := ∑ β ∈ c.support.erase 0,
    WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) (c.coeff β) * WeylAlgebra.DMonomial ℂ β
  have hR : R ∈ idealAllD4 :=
    sum_mem fun β hβ ↦ idealAllD4.smul_mem _
      (DMonomial_mem_idealAllD4_of_ne_zero (Finset.ne_of_mem_erase hβ))
  rw [hdecomp]
  have hact : (WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) (c.coeff 0) + R) •
      (1 : MvPolynomial (Fin 4) ℂ) = c.coeff 0 := by
    rw [add_smul, idealAllD4_smul_one hR, add_zero, WeylAlgebra.ofMvPolynomialX_smul, mul_one]
  rw [hact, add_sub_cancel_left]
  exact hR

private lemma smul_one_eq_zero_iff_mem_idealAllD4 (Q : WeylAlgebra ℂ (Fin 4)) :
    Q • (1 : MvPolynomial (Fin 4) ℂ) = 0 ↔ Q ∈ idealAllD4 :=
  ⟨fun h0 ↦ by simpa [h0] using exists_sub_ofMvPolynomialX_mem_idealAllD4 Q,
    idealAllD4_smul_one⟩

private lemma partialFourier24_mem_idealAllD4_iff (P : WeylAlgebra ℂ (Fin 4)) :
    partialFourier24 P ∈ idealAllD4 ↔ P ∈ idealJYXN2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsym : ∀ Q ∈ idealAllD4, partialFourier24.symm Q ∈ idealJYXN2 := by
      intro Q hQ
      refine Submodule.span_induction (p := fun u _ ↦ partialFourier24.symm u ∈ idealJYXN2)
        ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
        (fun a b _ hb ↦ by
          change partialFourier24.symm (a * b) ∈ idealJYXN2
          rw [map_mul]; exact idealJYXN2.smul_mem _ hb) hQ
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · rw [partialFourier24_symm_D]; exact Submodule.subset_span (by simp)
      · rw [partialFourier24_symm_D]; exact Submodule.subset_span (by simp)
      · rw [partialFourier24_symm_D]; exact Submodule.subset_span (by simp)
      · rw [partialFourier24_symm_D]; exact Submodule.subset_span (by simp)
    simpa using hsym (partialFourier24 P) h
  · refine Submodule.span_induction (p := fun u _ ↦ partialFourier24 u ∈ idealAllD4)
      ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun a b _ hb ↦ by
        change partialFourier24 (a * b) ∈ idealAllD4
        rw [map_mul]; exact idealAllD4.smul_mem _ hb) h
    rintro _ (rfl | rfl | rfl | rfl)
    · exact show partialFourier24 (WeylAlgebra.D ℂ 0) ∈ idealAllD4 by
        rw [partialFourier24_D]; exact Submodule.subset_span ⟨0, by simp⟩
    · exact show partialFourier24 (WeylAlgebra.X ℂ 1) ∈ idealAllD4 by
        rw [partialFourier24_X]; exact Submodule.subset_span ⟨1, by simp⟩
    · exact show partialFourier24 (WeylAlgebra.D ℂ 2) ∈ idealAllD4 by
        rw [partialFourier24_D]; exact Submodule.subset_span ⟨2, by simp⟩
    · exact show partialFourier24 (WeylAlgebra.X ℂ 3) ∈ idealAllD4 by
        rw [partialFourier24_X]; exact Submodule.subset_span ⟨3, by simp⟩

local instance instRingHomInvPairPF24N2 :
    RingHomInvPair partialFourier24.toRingEquiv.toRingHom
      partialFourier24.symm.toRingEquiv.toRingHom :=
  ⟨RingHom.ext partialFourier24.symm_apply_apply,
    RingHom.ext partialFourier24.apply_symm_apply⟩

local instance instRingHomInvPairPF24SymmN2 :
    RingHomInvPair partialFourier24.symm.toRingEquiv.toRingHom
      partialFourier24.toRingEquiv.toRingHom :=
  ⟨RingHom.ext partialFourier24.apply_symm_apply,
    RingHom.ext partialFourier24.symm_apply_apply⟩

/-- Semilinear isomorphism $\mathcal{B}_{Y|X} \simeq \mathbb{C}[z_1, z_2, z_3, z_4]$ over
`partialFourier24.toRingHom` sending $\delta(z_2, z_4)$ to $1$. -/
noncomputable def moduleBYXN2SemilinearEquiv :
    moduleBYXN2 ≃ₛₗ[partialFourier24.toRingHom] MvPolynomial (Fin 4) ℂ where
  toFun := Quotient.lift
    (fun P ↦ partialFourier24 P • (1 : MvPolynomial (Fin 4) ℂ)) fun P Q hPQ ↦ by
      have hmem : P - Q ∈ idealJYXN2 := (Submodule.quotientRel_def idealJYXN2).mp hPQ
      have h0 : partialFourier24 (P - Q) • (1 : MvPolynomial (Fin 4) ℂ) = 0 :=
        (smul_one_eq_zero_iff_mem_idealAllD4 _).mpr
          ((partialFourier24_mem_idealAllD4_iff _).mpr hmem)
      rw [map_sub, sub_smul, sub_eq_zero] at h0; exact h0
  invFun f :=
    Submodule.Quotient.mk (partialFourier24.symm (WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) f))
  left_inv x := by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective idealJYXN2 x
    change Submodule.Quotient.mk
      (partialFourier24.symm (WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) (partialFourier24 P • 1))) =
      Submodule.Quotient.mk P
    rw [Submodule.Quotient.eq, ← partialFourier24_mem_idealAllD4_iff, map_sub,
      AlgEquiv.apply_symm_apply]
    simpa [neg_sub] using idealAllD4.neg_mem (exists_sub_ofMvPolynomialX_mem_idealAllD4 _)
  right_inv f := by
    change partialFourier24
      (partialFourier24.symm (WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) f)) • 1 = f
    rw [AlgEquiv.apply_symm_apply, WeylAlgebra.ofMvPolynomialX_smul, mul_one]
  map_add' x y := by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective idealJYXN2 x
    obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective idealJYXN2 y
    change partialFourier24 (P + Q) • 1 = partialFourier24 P • 1 + partialFourier24 Q • 1
    rw [map_add, add_smul]
  map_smul' Q x := by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective idealJYXN2 x
    change partialFourier24 (Q * P) • 1 = partialFourier24 Q • (partialFourier24 P • 1)
    rw [map_mul, mul_smul]

@[simp]
theorem moduleBYXN2SemilinearEquiv_mk (P : WeylAlgebra ℂ (Fin 4)) :
    moduleBYXN2SemilinearEquiv (Submodule.Quotient.mk P) =
      partialFourier24 P • (1 : MvPolynomial (Fin 4) ℂ) := by rfl

@[simp]
theorem moduleBYXN2SemilinearEquiv_delta24 :
    moduleBYXN2SemilinearEquiv delta24 = 1 := by
  rw [delta24_def, moduleBYXN2SemilinearEquiv_mk, map_one, one_smul]

/-- Underlying $\mathbb{C}$-linear equivalence between $\mathcal{B}_{Y|X}$ and
$\mathbb{C}[z_1, z_2, z_3, z_4]$ induced by `moduleBYXN2SemilinearEquiv`. -/
noncomputable def moduleBYXN2LinearEquiv : moduleBYXN2 ≃ₗ[ℂ] MvPolynomial (Fin 4) ℂ where
  toFun := moduleBYXN2SemilinearEquiv
  invFun f :=
    Submodule.Quotient.mk (partialFourier24.symm (WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) f))
  left_inv := moduleBYXN2SemilinearEquiv.left_inv
  right_inv := moduleBYXN2SemilinearEquiv.right_inv
  map_add' := moduleBYXN2SemilinearEquiv.map_add
  map_smul' r x := by
    rw [RingHom.id_apply, ← algebraMap_smul (WeylAlgebra ℂ (Fin 4)) r x,
      moduleBYXN2SemilinearEquiv.map_smulₛₗ]
    change partialFourier24 (algebraMap ℂ (WeylAlgebra ℂ (Fin 4)) r) •
      moduleBYXN2SemilinearEquiv x = r • moduleBYXN2SemilinearEquiv x
    rw [AlgEquiv.commutes, algebraMap_smul]

@[simp]
theorem moduleBYXN2LinearEquiv_apply (x : moduleBYXN2) :
    moduleBYXN2LinearEquiv x = moduleBYXN2SemilinearEquiv x := by rfl

@[simp]
theorem moduleBYXN2LinearEquiv_symm_apply (f : MvPolynomial (Fin 4) ℂ) :
    moduleBYXN2LinearEquiv.symm f =
      Submodule.Quotient.mk
        (partialFourier24.symm (WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) f)) := by rfl

/-- $\mathcal{B}_{Y|X}$ is a simple left `WeylAlgebra ℂ (Fin 4)`-module. -/
scoped instance instIsSimpleModuleBYXN2 : IsSimpleModule (WeylAlgebra ℂ (Fin 4)) moduleBYXN2 := by
  rw [isSimpleModule_iff]
  have _ : Nontrivial moduleBYXN2 := moduleBYXN2LinearEquiv.toEquiv.nontrivial
  refine isSimpleOrder_iff_isCoatom_bot.mpr ⟨bot_ne_top, fun S hS ↦ ?_⟩
  let S' : Submodule (WeylAlgebra ℂ (Fin 4)) (MvPolynomial (Fin 4) ℂ) :=
    { carrier := moduleBYXN2SemilinearEquiv '' (S : Set moduleBYXN2)
      zero_mem' := ⟨0, S.zero_mem, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, S.add_mem hx hy, map_add _ x y⟩
      smul_mem' := by
        rintro Q _ ⟨x, hx, rfl⟩
        refine ⟨partialFourier24.symm Q • x, S.smul_mem _ hx, ?_⟩
        rw [moduleBYXN2SemilinearEquiv.map_smulₛₗ]
        change partialFourier24 (partialFourier24.symm Q) • _ = _
        rw [AlgEquiv.apply_symm_apply] }
  have hS'_ne : S' ≠ ⊥ := by
    obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_of_gt hS)
    intro hbot
    have hmem : moduleBYXN2SemilinearEquiv x ∈
        (⊥ : Submodule (WeylAlgebra ℂ (Fin 4)) (MvPolynomial (Fin 4) ℂ)) := by
      rw [← hbot]; exact ⟨x, hxS, rfl⟩
    rw [Submodule.mem_bot] at hmem
    exact hx0 (moduleBYXN2SemilinearEquiv.injective (hmem.trans (map_zero _).symm))
  have hS'_top : S' = ⊤ := (eq_bot_or_eq_top S').resolve_left hS'_ne
  refine eq_top_iff.mpr fun x _ ↦ ?_
  rcases (hS'_top ▸ Submodule.mem_top : moduleBYXN2SemilinearEquiv x ∈ S') with ⟨y, hy, hyx⟩
  exact moduleBYXN2SemilinearEquiv.injective hyx ▸ hy

private lemma ofMvPolynomialX_mem_bernsteinFiltration {k : ℕ} {f : MvPolynomial (Fin 4) ℂ}
    (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin 4) ℂ k) :
    WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) f ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) k := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hf; rw [f.as_sum, map_sum]
  refine sum_mem fun α hα ↦ ?_
  rw [WeylAlgebra.ofMvPolynomialX_monomial]
  have hdeg : (α.sum fun _ d ↦ d) + ((0 : Fin 4 →₀ ℕ).sum fun _ d ↦ d) ≤ k := by
    simpa using (MvPolynomial.le_totalDegree hα).trans hf
  have hmon := WeylAlgebra.XMonomial_mul_DMonomial_mem_bernsteinFiltration (k := ℂ) hdeg
  rw [WeylAlgebra.DMonomial_zero, mul_one] at hmon; exact Submodule.smul_mem _ _ hmon

private lemma map_quotientFiltration_moduleBYXN2LinearEquiv (k : ℕ) :
    (Algebra.Filtration.quotientFiltration
      (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) idealJYXN2 k).map
        moduleBYXN2LinearEquiv.toLinearMap =
      MvPolynomial.restrictTotalDegree (Fin 4) ℂ k := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [Algebra.Filtration.quotientFiltration_def] at hx; rcases hx with ⟨P, hP, rfl⟩
    have hPF : partialFourier24 P ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) k :=
      (partialFourier24_mem_bernsteinFiltration_iff k P).mpr hP
    have h1 : (1 : MvPolynomial (Fin 4) ℂ) ∈ MvPolynomial.restrictTotalDegree (Fin 4) ℂ 0 := by
      rw [MvPolynomial.mem_restrictTotalDegree]; simp
    change partialFourier24 P • (1 : MvPolynomial (Fin 4) ℂ) ∈ _
    simpa using (WeylAlgebra.isBernsteinFiltration_restrictTotalDegree ℂ (Fin 4)).smul_mem hPF h1
  · intro f hf
    refine ⟨moduleBYXN2LinearEquiv.symm f, ?_, moduleBYXN2LinearEquiv.apply_symm_apply f⟩
    rw [SetLike.mem_coe, Algebra.Filtration.quotientFiltration_def]
    refine ⟨partialFourier24.symm (WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) f), ?_, rfl⟩
    exact (partialFourier24_mem_bernsteinFiltration_iff k _).mp
      (by simpa using ofMvPolynomialX_mem_bernsteinFiltration hf)

private noncomputable def quotientFiltrationBYXStepEquiv (k : ℕ) :
    Algebra.Filtration.quotientFiltration
      (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) idealJYXN2 k ≃ₗ[ℂ]
      MvPolynomial.restrictTotalDegree (Fin 4) ℂ k :=
  (Submodule.equivMapOfInjective moduleBYXN2LinearEquiv.toLinearMap
    moduleBYXN2LinearEquiv.injective _).trans
    (LinearEquiv.ofEq _ _ (map_quotientFiltration_moduleBYXN2LinearEquiv k))

private lemma monotone_quotientFiltration_BYXN2 :
    Monotone (Algebra.Filtration.quotientFiltration
      (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) idealJYXN2) :=
  fun m n hmn ↦ by
    rw [Algebra.Filtration.quotientFiltration_def, Algebra.Filtration.quotientFiltration_def]
    exact Submodule.map_mono (WeylAlgebra.bernsteinFiltration_mono hmn)

/-- Module filtration instance on the quotient Bernstein filtration of $\mathcal{B}_{Y|X}$. -/
scoped instance instIsModuleFiltrationQuotientBYXN2 :
    IsModuleFiltration (WeylAlgebra.bernsteinFiltration ℂ (Fin 4))
      (Algebra.Filtration.prev (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)))
      (Algebra.Filtration.quotientFiltration
        (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) idealJYXN2)
      (Algebra.Filtration.modulePrev
        (Algebra.Filtration.quotientFiltration
          (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) idealJYXN2)) :=
  Algebra.Filtration.isModuleFiltration monotone_quotientFiltration_BYXN2

/-- The quotient Bernstein filtration on $\mathcal{B}_{Y|X}$ has Hilbert–Bernstein polynomial
`Polynomial.preHilbertPoly ℚ 4 0`. -/
theorem hasHilbertBernsteinPoly_moduleBYXN2 :
    WeylAlgebra.HasHilbertBernsteinPoly ℂ
      (Algebra.Filtration.quotientFiltration
        (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) idealJYXN2)
      (Polynomial.preHilbertPoly ℚ 4 0) := by
  have hpoly := WeylAlgebra.hasHilbertBernsteinPoly_restrictTotalDegree (K := ℂ) (σ := Fin 4)
  rw [Fintype.card_fin] at hpoly
  obtain ⟨_, k₀, hk₀⟩ := (WeylAlgebra.hasHilbertBernsteinPoly_iff _ _).mp hpoly
  refine (WeylAlgebra.hasHilbertBernsteinPoly_iff _ _).mpr ⟨fun k ↦ ?_, k₀, fun k hk ↦ ?_⟩
  · exact Module.Finite.equiv (quotientFiltrationBYXStepEquiv k).symm
  · rw [(quotientFiltrationBYXStepEquiv k).finrank_eq]
    exact hk₀ k hk

/-- The quotient Bernstein filtration on $\mathcal{B}_{Y|X}$ is a holonomic filtration. -/
theorem isHolonomicFiltration_moduleBYXN2 :
    WeylAlgebra.IsHolonomicFiltration ℂ (Fin 4)
      (Algebra.Filtration.quotientFiltration
        (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) idealJYXN2) := by
  have hhol := WeylAlgebra.isHolonomicFiltration_restrictTotalDegree (K := ℂ) (σ := Fin 4)
  obtain ⟨_, _, _, C, k₀, hbound⟩ :=
    (WeylAlgebra.isHolonomicFiltration_iff ℂ (Fin 4) _).mp hhol
  refine (WeylAlgebra.isHolonomicFiltration_iff ℂ (Fin 4) _).mpr
    ⟨(WeylAlgebra.isBernsteinFiltration_iff ℂ (Fin 4) _).mpr
      ⟨monotone_quotientFiltration_BYXN2,
        fun _ _ _ ha _ hm ↦ SetLike.GradedSMul.smul_mem ha hm⟩,
     top_unique fun x _ ↦ by
       obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective idealJYXN2 x
       obtain ⟨k, hk⟩ :=
         Algebra.Filtration.exists_mem (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) P
       exact Submodule.mem_iSup_of_mem k
         ((Algebra.Filtration.mem_pushforwardModuleFiltration_iff _ _ k _).mpr ⟨P, hk, rfl⟩),
     fun k ↦ Module.Finite.equiv (quotientFiltrationBYXStepEquiv k).symm,
     C, k₀, fun k hk ↦ ?_⟩
  rw [(quotientFiltrationBYXStepEquiv k).finrank_eq]
  exact hbound k hk

/-- The Bernstein multiplicity of $\mathcal{B}_{Y|X}$ (`moduleBYXN2`) is $1$. -/
theorem bernsteinMultiplicity_moduleBYXN2 :
    (∃ (Γ : ℕ → Submodule ℂ moduleBYXN2) (χ : ℚ[X]),
      WeylAlgebra.IsHolonomicFiltration ℂ (Fin 4) Γ ∧
        WeylAlgebra.HasHilbertBernsteinPoly ℂ Γ χ ∧
        WeylAlgebra.bernsteinMultiplicity 4 χ = 1) ∧
    (∀ χ : ℚ[X],
      WeylAlgebra.HasHilbertBernsteinPoly ℂ
        (Algebra.Filtration.quotientFiltration
          (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) idealJYXN2) χ →
        WeylAlgebra.bernsteinMultiplicity 4 χ = 1) := by
  refine ⟨⟨_, Polynomial.preHilbertPoly ℚ 4 0, isHolonomicFiltration_moduleBYXN2,
      hasHilbertBernsteinPoly_moduleBYXN2,
      (WeylAlgebra.bernsteinMultiplicity_preHilbertPoly 4).2⟩,
    fun χ hχ ↦ ?_⟩
  rw [hχ.unique hasHilbertBernsteinPoly_moduleBYXN2]
  exact (WeylAlgebra.bernsteinMultiplicity_preHilbertPoly 4).2

/-- $\mathcal{B}_{Y|X}$ is a holonomic left `WeylAlgebra ℂ (Fin 4)`-module. -/
theorem isHolonomic_moduleBYXN2 : WeylAlgebra.IsHolonomic ℂ (Fin 4) moduleBYXN2 := by
  exact (WeylAlgebra.isHolonomic_iff ℂ (Fin 4) moduleBYXN2).mpr
    ⟨_, isHolonomicFiltration_moduleBYXN2⟩

/-! ### Conormal characteristic ideal of $\mathcal{B}_{Y|X}$ -/

private noncomputable def evalConormalAlgHom :
    MvPolynomial (Fin 4 ⊕ Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.aeval (Sum.elim
    (fun i : Fin 4 ↦ if i = 1 ∨ i = 3 then 0 else MvPolynomial.X i)
    (fun i : Fin 4 ↦ if i = 1 ∨ i = 3 then MvPolynomial.X i else 0))

private noncomputable def secConormalAlgHom :
    MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4 ⊕ Fin 4) ℂ :=
  MvPolynomial.aeval (fun i : Fin 4 ↦
    if i = 1 ∨ i = 3 then MvPolynomial.X (Sum.inr i) else MvPolynomial.X (Sum.inl i))

private noncomputable def twistSignPoly :
    MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun i : Fin 4 ↦
      if i = 1 ∨ i = 3 then -MvPolynomial.X i else MvPolynomial.X i))
    (MvPolynomial.aeval (fun i : Fin 4 ↦
      if i = 1 ∨ i = 3 then -MvPolynomial.X i else MvPolynomial.X i))
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)

private noncomputable def opConormalAlgHom :
    MvPolynomial (Fin 4) ℂ →ₐ[ℂ] WeylAlgebra ℂ (Fin 4) :=
  (partialFourier24.symm.toAlgHom.comp (WeylAlgebra.ofMvPolynomialX ℂ (Fin 4))).comp
    twistSignPoly.toAlgHom

private noncomputable def conormalIdealN2 : Ideal (MvPolynomial (Fin 4 ⊕ Fin 4) ℂ) :=
  Ideal.span {MvPolynomial.X (Sum.inr 0), MvPolynomial.X (Sum.inl 1),
    MvPolynomial.X (Sum.inr 2), MvPolynomial.X (Sum.inl 3)}

private lemma ker_evalConormalAlgHom_eq :
    RingHom.ker evalConormalAlgHom.toRingHom = conormalIdealN2 := by
  refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr ?_)
  · have hq : (Ideal.Quotient.mk conormalIdealN2).comp
        (secConormalAlgHom.toRingHom.comp evalConormalAlgHom.toRingHom) =
        Ideal.Quotient.mk conormalIdealN2 := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change Ideal.Quotient.mk conormalIdealN2
          (secConormalAlgHom (evalConormalAlgHom (MvPolynomial.C r))) = _
        simp
      · rintro (i | i) <;> fin_cases i
        · simp [evalConormalAlgHom, secConormalAlgHom]
        · rw [RingHom.comp_apply, RingHom.comp_apply]
          change Ideal.Quotient.mk conormalIdealN2 (secConormalAlgHom
            (evalConormalAlgHom (MvPolynomial.X (Sum.inl 1)))) = _
          rw [show evalConormalAlgHom (MvPolynomial.X (Sum.inl 1)) = 0 by
            simp [evalConormalAlgHom], map_zero, map_zero, eq_comm]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
        · simp [evalConormalAlgHom, secConormalAlgHom]
        · rw [RingHom.comp_apply, RingHom.comp_apply]
          change Ideal.Quotient.mk conormalIdealN2 (secConormalAlgHom
            (evalConormalAlgHom (MvPolynomial.X (Sum.inl 3)))) = _
          rw [show evalConormalAlgHom (MvPolynomial.X (Sum.inl 3)) = 0 by
            simp [evalConormalAlgHom], map_zero, map_zero, eq_comm]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
        · rw [RingHom.comp_apply, RingHom.comp_apply]
          change Ideal.Quotient.mk conormalIdealN2 (secConormalAlgHom
            (evalConormalAlgHom (MvPolynomial.X (Sum.inr 0)))) = _
          rw [show evalConormalAlgHom (MvPolynomial.X (Sum.inr 0)) = 0 by
            simp [evalConormalAlgHom], map_zero, map_zero, eq_comm]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
        · simp [evalConormalAlgHom, secConormalAlgHom]
        · rw [RingHom.comp_apply, RingHom.comp_apply]
          change Ideal.Quotient.mk conormalIdealN2 (secConormalAlgHom
            (evalConormalAlgHom (MvPolynomial.X (Sum.inr 2)))) = _
          rw [show evalConormalAlgHom (MvPolynomial.X (Sum.inr 2)) = 0 by
            simp [evalConormalAlgHom], map_zero, map_zero, eq_comm]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
        · simp [evalConormalAlgHom, secConormalAlgHom]
    have hmk := RingHom.congr_fun hq p
    change Ideal.Quotient.mk conormalIdealN2 (secConormalAlgHom (evalConormalAlgHom p)) =
      Ideal.Quotient.mk conormalIdealN2 p at hmk
    have hp0 : evalConormalAlgHom p = 0 := hp
    rw [hp0, map_zero, map_zero] at hmk
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk.symm
  · rintro _ (rfl | rfl | rfl | rfl) <;>
      change evalConormalAlgHom _ = 0 <;> simp [evalConormalAlgHom]

private lemma symbol_one_mem_annihilator_BYX {g : WeylAlgebra ℂ (Fin 4)}
    (hg1 : g ∈ WeylAlgebra.bernsteinFiltration ℂ (Fin 4) 1) (hgJ : g ∈ idealJYXN2) :
    Algebra.Filtration.symbol (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) 1 ⟨g, hg1⟩ ∈
      Module.annihilator
        (Algebra.Filtration.AssociatedGraded (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)))
        (Algebra.Filtration.AssociatedGradedModule
          (Algebra.Filtration.quotientFiltration
            (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) idealJYXN2)) := by
  let F := WeylAlgebra.bernsteinFiltration ℂ (Fin 4)
  let Γ := Algebra.Filtration.quotientFiltration F idealJYXN2
  rw [Module.mem_annihilator]
  intro y
  induction y using DirectSum.induction_on with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [smul_add, ih₁, ih₂, add_zero]
  | of q v =>
    obtain ⟨m, rfl⟩ := Algebra.Filtration.modulePrincipalSymbol_surjective Γ q v
    rw [← DirectSum.lof_eq_of ℂ, Algebra.Filtration.lof_modulePrincipalSymbol,
      Algebra.Filtration.symbol_smul_moduleSymbol, Algebra.Filtration.moduleSymbol_eq_zero_iff]
    obtain ⟨P, hPq, hPm⟩ :=
      (Algebra.Filtration.mem_pushforwardModuleFiltration_iff F idealJYXN2.mkQ q m.1).mp m.2
    change g • m.1 ∈ Algebra.Filtration.modulePrev Γ (1 + q)
    rw [← hPm]
    change Submodule.Quotient.mk (g * P) ∈ Algebra.Filtration.modulePrev Γ (1 + q)
    have hsplit : g * P = P * g + ⁅g, P⁆ := by
      change g * P = P * g + (g * P - P * g); abel
    have hPg : Submodule.Quotient.mk (P * g) = (0 : moduleBYXN2) :=
      (Submodule.Quotient.mk_eq_zero idealJYXN2).mpr (idealJYXN2.smul_mem P hgJ)
    rw [hsplit, Submodule.Quotient.mk_add, hPg, zero_add]
    cases q with
    | zero =>
      have hlie0 : ⁅g, P⁆ = 0 :=
        WeylAlgebra.lie_eq_zero_of_bernsteinFiltration (Or.inr (Or.inl rfl)) hg1 hPq
      simp [hlie0]
    | succ q =>
      rw [Nat.one_add, Algebra.Filtration.modulePrev_succ]
      have hlie := WeylAlgebra.lie_mem_bernsteinFiltration_sub_two hg1 hPq
      have hidx : 1 + (q + 1) - 2 ≤ q + 1 := by omega
      exact (Algebra.Filtration.mem_pushforwardModuleFiltration_iff F idealJYXN2.mkQ
        (q + 1) _).mpr ⟨⁅g, P⁆, WeylAlgebra.bernsteinFiltration_mono hidx hlie, rfl⟩

private lemma conormalIdealN2_le_comap_annihilator_BYX :
    conormalIdealN2 ≤
      (Module.annihilator
        (Algebra.Filtration.AssociatedGraded (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)))
        (Algebra.Filtration.AssociatedGradedModule
          (Algebra.Filtration.quotientFiltration
            (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) idealJYXN2))).comap
        (WeylAlgebra.associatedGradedBernsteinEquiv ℂ (Fin 4)).toRingHom := by
  refine Ideal.span_le.mpr ?_
  rintro _ (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_comap] <;>
    change WeylAlgebra.associatedGradedBernsteinEquiv ℂ (Fin 4) _ ∈ _ <;>
    simp only [WeylAlgebra.associatedGradedBernsteinEquiv_X_inl,
      WeylAlgebra.associatedGradedBernsteinEquiv_X_inr] <;>
    exact symbol_one_mem_annihilator_BYX _ (Submodule.subset_span (by simp))

private def IsConormalSymbol (m : ℕ) (f : MvPolynomial (Fin 4) ℂ) : Prop :=
  ∃ a : WeylAlgebra.bernsteinFiltration ℂ (Fin 4) m, a.1 = opConormalAlgHom f ∧
    WeylAlgebra.associatedGradedBernsteinEquiv ℂ (Fin 4) (secConormalAlgHom f) =
      Algebra.Filtration.symbol (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) m a

private lemma isConormalSymbol_C (c : ℂ) : IsConormalSymbol 0 (MvPolynomial.C c) := by
  have hmem : opConormalAlgHom (MvPolynomial.C c) ∈
      WeylAlgebra.bernsteinFiltration ℂ (Fin 4) 0 := by
    rw [show opConormalAlgHom (MvPolynomial.C c) = algebraMap ℂ _ c by
      simp [opConormalAlgHom, twistSignPoly]]
    exact Algebra.Filtration.algebraMap_mem_step _ c 0
  refine ⟨⟨opConormalAlgHom (MvPolynomial.C c), hmem⟩, rfl, ?_⟩
  have hlhs : WeylAlgebra.associatedGradedBernsteinEquiv ℂ (Fin 4)
      (secConormalAlgHom (MvPolynomial.C c)) = c • 1 := by
    rw [show secConormalAlgHom (MvPolynomial.C c) = MvPolynomial.C c by simp [secConormalAlgHom],
      ← RingHom.congr_fun (MvPolynomial.algebraMap_eq ℂ (Fin 4 ⊕ Fin 4)) c,
      AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
  have hsub : (⟨opConormalAlgHom (MvPolynomial.C c), hmem⟩ :
      WeylAlgebra.bernsteinFiltration ℂ (Fin 4) 0) = c • ⟨1, SetLike.one_mem_graded _⟩ :=
    Subtype.ext (by simp [opConormalAlgHom, twistSignPoly, Algebra.algebraMap_eq_smul_one])
  rw [hlhs, hsub, map_smul, Algebra.Filtration.symbol_one]

private lemma isConormalSymbol_X (i : Fin 4) : IsConormalSymbol 1 (MvPolynomial.X i) := by
  fin_cases i <;>
    exact ⟨⟨_, by simp [opConormalAlgHom, twistSignPoly,
        WeylAlgebra.X_mem_bernsteinFiltration_one, WeylAlgebra.D_mem_bernsteinFiltration_one]⟩,
      rfl, by simp [secConormalAlgHom, opConormalAlgHom, twistSignPoly,
        WeylAlgebra.associatedGradedBernsteinEquiv_X_inl,
        WeylAlgebra.associatedGradedBernsteinEquiv_X_inr]⟩

private lemma isConormalSymbol_mul {p q : ℕ} {f g : MvPolynomial (Fin 4) ℂ}
    (hf : IsConormalSymbol p f) (hg : IsConormalSymbol q g) :
    IsConormalSymbol (p + q) (f * g) := by
  rcases hf with ⟨⟨af, hmf⟩, rfl, hsf⟩; rcases hg with ⟨⟨ag, hmg⟩, rfl, hsg⟩
  refine ⟨⟨opConormalAlgHom (f * g), by rw [map_mul]; exact SetLike.mul_mem_graded hmf hmg⟩,
    rfl, ?_⟩
  rw [map_mul, map_mul, hsf, hsg, Algebra.Filtration.symbol_mul_symbol]
  exact congrArg (Algebra.Filtration.symbol _ (p + q)) (Subtype.ext (map_mul _ _ _).symm)

private lemma isConormalSymbol_pow (i : Fin 4) (k : ℕ) :
    IsConormalSymbol k (MvPolynomial.X i ^ k) := by
  induction k with
  | zero => simpa using isConormalSymbol_C 1
  | succ k ih => rw [pow_succ]; exact isConormalSymbol_mul ih (isConormalSymbol_X i)

private lemma isConormalSymbol_add {m : ℕ} {f g : MvPolynomial (Fin 4) ℂ}
    (hf : IsConormalSymbol m f) (hg : IsConormalSymbol m g) : IsConormalSymbol m (f + g) := by
  rcases hf with ⟨⟨af, hmf⟩, rfl, hsf⟩; rcases hg with ⟨⟨ag, hmg⟩, rfl, hsg⟩
  refine ⟨⟨opConormalAlgHom (f + g), by rw [map_add]; exact add_mem hmf hmg⟩, rfl, ?_⟩
  rw [map_add, map_add, hsf, hsg, ← map_add (Algebra.Filtration.symbol _ m)]
  exact congrArg (Algebra.Filtration.symbol _ m) (Subtype.ext (map_add _ _ _).symm)

private lemma monomial_fin4_decomp (α : Fin 4 →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial α c = MvPolynomial.C c *
      (MvPolynomial.X 0 ^ α 0 * MvPolynomial.X 1 ^ α 1 *
        MvPolynomial.X 2 ^ α 2 * MvPolynomial.X 3 ^ α 3) ∧
    (α.sum fun _ n ↦ n) = α 0 + α 1 + α 2 + α 3 := by
  have hsum_α : α = Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) +
      Finsupp.single 2 (α 2) + Finsupp.single 3 (α 3) := by ext j; fin_cases j <;> simp
  refine ⟨?_, by conv_lhs => rw [hsum_α]; simp [Finsupp.sum_add_index']⟩
  conv_lhs => rw [← mul_one c, ← MvPolynomial.C_mul_monomial, hsum_α]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma associatedGraded_secConormal_homogeneous {m : ℕ} {h : MvPolynomial (Fin 4) ℂ}
    (hh : h.IsHomogeneous m) : IsConormalSymbol m h := by
  have hmon (α : Fin 4 →₀ ℕ) (c : ℂ) :
      IsConormalSymbol (α.sum fun _ n ↦ n) (MvPolynomial.monomial α c) := by
    obtain ⟨hα_eq, hdeg_eq⟩ := monomial_fin4_decomp α c
    rw [hα_eq, hdeg_eq, ← zero_add (α 0 + α 1 + α 2 + α 3)]
    exact isConormalSymbol_mul (isConormalSymbol_C c)
      (isConormalSymbol_mul (isConormalSymbol_mul
        (isConormalSymbol_mul (isConormalSymbol_pow 0 (α 0)) (isConormalSymbol_pow 1 (α 1)))
        (isConormalSymbol_pow 2 (α 2))) (isConormalSymbol_pow 3 (α 3)))
  have hdeg_supp : ∀ α ∈ h.support, (α.sum fun _ n ↦ n) = m := fun α hα ↦ by
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using
      hh (MvPolynomial.mem_support_iff.mp hα)
  have hall : ∀ s : Finset (Fin 4 →₀ ℕ), s ⊆ h.support →
      IsConormalSymbol m (∑ α ∈ s, MvPolynomial.monomial α (h.coeff α)) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp, by simp⟩
    | insert α s hαs ih =>
      intro hsub; rw [Finset.sum_insert hαs]
      have hαm : (α.sum fun _ n ↦ n) = m := hdeg_supp α (hsub (Finset.mem_insert_self α s))
      exact isConormalSymbol_add (hαm ▸ hmon α (h.coeff α))
        (ih (Finset.Subset.trans (Finset.subset_insert α s) hsub))
  simpa [← h.as_sum] using hall h.support Finset.Subset.rfl

private lemma twistSignPoly_totalDegree (f : MvPolynomial (Fin 4) ℂ) :
    (twistSignPoly f).totalDegree = f.totalDegree := by
  have hpow_deg (i : Fin 4) (n : ℕ) : (twistSignPoly (MvPolynomial.X i ^ n)).totalDegree ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hXi : (twistSignPoly (MvPolynomial.X i)).totalDegree ≤ 1 := by
        fin_cases i <;>
          simp [twistSignPoly, MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
      rw [pow_succ, map_mul]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih hXi)
  have hmon_deg (α : Fin 4 →₀ ℕ) (c : ℂ) :
      (twistSignPoly (MvPolynomial.monomial α c)).totalDegree ≤ α.sum fun _ n ↦ n := by
    obtain ⟨hα_eq, hdeg_eq⟩ := monomial_fin4_decomp α c
    have hCc : (twistSignPoly (MvPolynomial.C c)).totalDegree = 0 := by simp [twistSignPoly]
    rw [hα_eq, hdeg_eq, map_mul, map_mul, map_mul, map_mul]
    have h01 := (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (hpow_deg 0 (α 0)) (hpow_deg 1 (α 1)))
    have h012 := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h01 (hpow_deg 2 (α 2)))
    have h0123 := (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add h012 (hpow_deg 3 (α 3)))
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hCc, zero_add]; exact h0123)
  have hle (g : MvPolynomial (Fin 4) ℂ) : (twistSignPoly g).totalDegree ≤ g.totalDegree := by
    have hsum : ∀ s : Finset (Fin 4 →₀ ℕ), s ⊆ g.support →
        (∑ α ∈ s, twistSignPoly (MvPolynomial.monomial α (g.coeff α))).totalDegree ≤
          g.totalDegree := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert α s hαs ih =>
        intro hsub; rw [Finset.sum_insert hαs]
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le
          ((hmon_deg α (g.coeff α)).trans
            (MvPolynomial.le_totalDegree (hsub (Finset.mem_insert_self α s))))
          (ih (Finset.Subset.trans (Finset.subset_insert α s) hsub)))
    conv_lhs => rw [g.as_sum, map_sum]
    exact hsum g.support Finset.Subset.rfl
  have hinv : twistSignPoly (twistSignPoly f) = f := by
    have heq : twistSignPoly.toAlgHom.comp twistSignPoly.toAlgHom = AlgHom.id ℂ _ :=
      MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [twistSignPoly]
    exact AlgHom.congr_fun heq f
  have h2 := hle (twistSignPoly f); rw [hinv] at h2; exact le_antisymm (hle f) h2

private lemma secConormal_eq_zero_of_mem_annihilator_BYX {q : MvPolynomial (Fin 4) ℂ}
    (hq : WeylAlgebra.associatedGradedBernsteinEquiv ℂ (Fin 4) (secConormalAlgHom q) ∈
      Module.annihilator
        (Algebra.Filtration.AssociatedGraded (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)))
        (Algebra.Filtration.AssociatedGradedModule
          (Algebra.Filtration.quotientFiltration
            (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) idealJYXN2))) :
    q = 0 := by
  by_contra hq0
  let F := WeylAlgebra.bernsteinFiltration ℂ (Fin 4)
  let Γ := Algebra.Filtration.quotientFiltration F idealJYXN2
  have hqd_ne : MvPolynomial.homogeneousComponent q.totalDegree q ≠ 0 := by
    obtain ⟨α, hαs, hαd⟩ := Finset.exists_mem_eq_sup q.support
      (MvPolynomial.support_nonempty.mpr hq0) (fun s ↦ s.sum fun _ e ↦ e)
    intro h0
    have hc0 : (MvPolynomial.homogeneousComponent q.totalDegree q).coeff α = 0 := by rw [h0]; simp
    have hdeg_α : α.degree = q.totalDegree := by
      change (∑ i ∈ α.support, α i) = q.totalDegree
      simpa [MvPolynomial.totalDegree, Finsupp.sum] using hαd.symm
    simp only [MvPolynomial.coeff_homogeneousComponent, hdeg_α, ↓reduceIte] at hc0
    exact (MvPolynomial.mem_support_iff.mp hαs) hc0
  have hsum_q : q = ∑ m ∈ Finset.range (q.totalDegree + 1),
      MvPolynomial.homogeneousComponent m q := (MvPolynomial.sum_homogeneousComponent q).symm
  have hδ0 : delta24 ∈ Γ 0 := by
    change delta24 ∈ Algebra.Filtration.quotientFiltration F idealJYXN2 0
    rw [Algebra.Filtration.quotientFiltration_def]; exact ⟨1, SetLike.one_mem_graded F, rfl⟩
  have hann := Module.mem_annihilator.mp hq (Algebra.Filtration.moduleSymbol Γ 0 ⟨delta24, hδ0⟩)
  rw [hsum_q, map_sum, map_sum, Finset.sum_smul] at hann
  have hdeg_d := congrArg (fun z : Algebra.Filtration.AssociatedGradedModule Γ ↦ z q.totalDegree)
    hann
  rw [DirectSum.zero_apply] at hdeg_d
  have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → Algebra.Filtration.AssociatedGradedModule Γ),
      (∑ m ∈ s, f m) q.totalDegree = ∑ m ∈ s, (f m) q.totalDegree := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
  rw [hsum_apply] at hdeg_d
  rcases associatedGraded_secConormal_homogeneous
      (MvPolynomial.homogeneousComponent_isHomogeneous q.totalDegree q) with
    ⟨⟨ad, hmem_d⟩, had_eq, hsym_d⟩
  have hsingle : ∑ m ∈ Finset.range (q.totalDegree + 1),
      ((WeylAlgebra.associatedGradedBernsteinEquiv ℂ (Fin 4)
        (secConormalAlgHom (MvPolynomial.homogeneousComponent m q))) •
        Algebra.Filtration.moduleSymbol Γ 0 ⟨delta24, hδ0⟩) q.totalDegree =
      ((WeylAlgebra.associatedGradedBernsteinEquiv ℂ (Fin 4)
        (secConormalAlgHom (MvPolynomial.homogeneousComponent q.totalDegree q))) •
        Algebra.Filtration.moduleSymbol Γ 0 ⟨delta24, hδ0⟩) q.totalDegree := by
    refine Finset.sum_eq_single q.totalDegree (fun m _ hmd ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot)
    rcases associatedGraded_secConormal_homogeneous
        (MvPolynomial.homogeneousComponent_isHomogeneous m q) with ⟨⟨am, hmem_m⟩, _, hsym_m⟩
    rw [hsym_m, Algebra.Filtration.symbol_smul_moduleSymbol, Algebra.Filtration.moduleSymbol_def,
      LinearMap.comp_apply, DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  rw [hsingle, hsym_d, Algebra.Filtration.symbol_smul_moduleSymbol] at hdeg_d
  have hadd0 : q.totalDegree + 0 = q.totalDegree := Nat.add_zero _
  have hprin0 : Algebra.Filtration.modulePrincipalSymbol Γ q.totalDegree
      ⟨ad • delta24, hadd0 ▸ SetLike.GradedSMul.smul_mem hmem_d hδ0⟩ = 0 := by
    simpa [Algebra.Filtration.moduleSymbol_def, DirectSum.lof_eq_of] using hdeg_d
  have hprev : ad • delta24 ∈ Algebra.Filtration.modulePrev Γ q.totalDegree :=
    (Algebra.Filtration.modulePrincipalSymbol_eq_zero_iff Γ _).mp hprin0
  change ad = _ at had_eq; rw [had_eq] at hprev
  have heval_op : moduleBYXN2LinearEquiv
      (opConormalAlgHom (MvPolynomial.homogeneousComponent q.totalDegree q) • delta24) =
      twistSignPoly (MvPolynomial.homogeneousComponent q.totalDegree q) := by
    rw [delta24_def]
    change partialFourier24
      (opConormalAlgHom (MvPolynomial.homogeneousComponent q.totalDegree q) * 1) •
      (1 : MvPolynomial (Fin 4) ℂ) = _
    rw [mul_one]
    change partialFourier24 (partialFourier24.symm (WeylAlgebra.ofMvPolynomialX ℂ (Fin 4)
      (twistSignPoly (MvPolynomial.homogeneousComponent q.totalDegree q)))) • 1 = _
    rw [AlgEquiv.apply_symm_apply, WeylAlgebra.ofMvPolynomialX_smul, mul_one]
  rcases eq_or_ne q.totalDegree 0 with hd0 | hd_pos
  · rw [hd0, Algebra.Filtration.modulePrev_zero, Submodule.mem_bot] at hprev
    rw [hd0] at heval_op hqd_ne; rw [hprev, map_zero] at heval_op
    exact hqd_ne (twistSignPoly.injective (heval_op.symm.trans (map_zero twistSignPoly).symm))
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos
    rw [hk, Algebra.Filtration.modulePrev_succ] at hprev; rw [hk] at heval_op hqd_ne
    have hmem_deg : twistSignPoly (MvPolynomial.homogeneousComponent (k + 1) q) ∈
        MvPolynomial.restrictTotalDegree (Fin 4) ℂ k := by
      rw [← map_quotientFiltration_moduleBYXN2LinearEquiv k]; exact ⟨_, hprev, heval_op⟩
    rw [MvPolynomial.mem_restrictTotalDegree, twistSignPoly_totalDegree] at hmem_deg
    have hdeg_eq : (MvPolynomial.homogeneousComponent (k + 1) q).totalDegree = k + 1 :=
      (MvPolynomial.homogeneousComponent_isHomogeneous (k + 1) q).totalDegree hqd_ne
    omega

/-- Under `WeylAlgebra.associatedGradedBernsteinEquiv ℂ (Fin 4)`, the characteristic radical ideal
of $\mathcal{B}_{Y|X}$ pulls back to the prime conormal ideal
$\langle \zeta_1, z_2, \zeta_3, z_4 \rangle \subset
\mathbb{C}[z_1, z_2, z_3, z_4, \zeta_1, \zeta_2, \zeta_3, \zeta_4]$. -/
theorem characteristicRadical_moduleBYXN2 :
    (Algebra.Filtration.characteristicRadical
      (WeylAlgebra.bernsteinFiltration ℂ (Fin 4))
      (Algebra.Filtration.quotientFiltration
        (WeylAlgebra.bernsteinFiltration ℂ (Fin 4)) idealJYXN2)).comap
      (WeylAlgebra.associatedGradedBernsteinEquiv ℂ (Fin 4)).toRingHom =
    Ideal.span {MvPolynomial.X (Sum.inr 0), MvPolynomial.X (Sum.inl 1),
      MvPolynomial.X (Sum.inr 2), MvPolynomial.X (Sum.inl 3)} := by
  let F := WeylAlgebra.bernsteinFiltration ℂ (Fin 4)
  let Γ := Algebra.Filtration.quotientFiltration F idealJYXN2
  change _ = conormalIdealN2
  refine le_antisymm (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [Ideal.mem_comap, Algebra.Filtration.characteristicRadical_def,
      Ideal.mem_radical_iff] at hp
    rcases hp with ⟨n, hn⟩
    rw [← map_pow] at hn
    have hdiff : p ^ n - secConormalAlgHom (evalConormalAlgHom (p ^ n)) ∈ conormalIdealN2 := by
      rw [← ker_evalConormalAlgHom_eq, RingHom.mem_ker]
      change evalConormalAlgHom (p ^ n - secConormalAlgHom (evalConormalAlgHom (p ^ n))) = 0
      have hsec : evalConormalAlgHom.comp secConormalAlgHom = AlgHom.id ℂ _ :=
        MvPolynomial.algHom_ext fun i ↦ by
          fin_cases i <;> simp [evalConormalAlgHom, secConormalAlgHom]
      rw [map_sub, ← AlgHom.comp_apply, hsec, AlgHom.id_apply, sub_self]
    have hdiff_ann := conormalIdealN2_le_comap_annihilator_BYX hdiff
    rw [Ideal.mem_comap, RingHom.map_sub] at hdiff_ann
    have hsec_ann : WeylAlgebra.associatedGradedBernsteinEquiv ℂ (Fin 4)
        (secConormalAlgHom (evalConormalAlgHom (p ^ n))) ∈
        Module.annihilator (Algebra.Filtration.AssociatedGraded F)
          (Algebra.Filtration.AssociatedGradedModule Γ) := by
      simpa [sub_sub_cancel] using sub_mem hn hdiff_ann
    have heval_pow : (evalConormalAlgHom p) ^ n = 0 := by
      rw [← map_pow]
      exact secConormal_eq_zero_of_mem_annihilator_BYX hsec_ann
    have hpow0 : ∀ (k : ℕ) (q : MvPolynomial (Fin 4) ℂ), q ^ k = 0 → q = 0 := by
      intro k q hk
      induction k with
      | zero => rw [pow_zero] at hk; exact absurd hk one_ne_zero
      | succ k ih =>
        rw [pow_succ] at hk
        exact (mul_eq_zero.mp hk).elim ih id
    rw [← ker_evalConormalAlgHom_eq, RingHom.mem_ker]
    exact hpow0 n _ heval_pow
  · rw [Ideal.mem_comap, Algebra.Filtration.characteristicRadical_def]
    exact Ideal.le_radical (conormalIdealN2_le_comap_annihilator_BYX hp)

/-! ### Sections $T_l$ and exact annihilator ideals $\mathcal{I}_{1l}$ -/

/-- Section $T_l = (z_1 \partial_2)^l \delta(z_2, z_4) \in \mathcal{B}_{Y|X}$ for
$l \in \mathbb{N}$. -/
noncomputable def sectionTlN2 (l : ℕ) : moduleBYXN2 :=
  ((WeylAlgebra.X ℂ (0 : Fin 4) * WeylAlgebra.D ℂ 1) ^ l) • delta24

/-- Unfolding of `sectionTlN2`. -/
theorem sectionTlN2_def (l : ℕ) :
    sectionTlN2 l = ((WeylAlgebra.X ℂ (0 : Fin 4) * WeylAlgebra.D ℂ 1) ^ l) • delta24 := by
  rfl

/-- Left ideal $\mathcal{I}_{1l} \subset \mathcal{D}$ generated by
$z_1 \partial_1 - l, \partial_1^{l+1}, z_2 \partial_2 + l + 1, z_2^{l+1}, \partial_3, z_4$. -/
noncomputable def idealI1N2 (l : ℕ) :
    Submodule (WeylAlgebra ℂ (Fin 4)) (WeylAlgebra ℂ (Fin 4)) :=
  Submodule.span (WeylAlgebra ℂ (Fin 4))
    { WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0 - (l : ℂ) • 1,
      WeylAlgebra.D ℂ 0 ^ (l + 1),
      WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 + ((l + 1 : ℕ) : ℂ) • 1,
      WeylAlgebra.X ℂ 1 ^ (l + 1),
      WeylAlgebra.D ℂ 2,
      WeylAlgebra.X ℂ 3 }

/-- Unfolding of `idealI1N2`. -/
theorem idealI1N2_def (l : ℕ) :
    idealI1N2 l = Submodule.span (WeylAlgebra ℂ (Fin 4))
      { WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0 - (l : ℂ) • 1,
        WeylAlgebra.D ℂ 0 ^ (l + 1),
        WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 + ((l + 1 : ℕ) : ℂ) • 1,
        WeylAlgebra.X ℂ 1 ^ (l + 1),
        WeylAlgebra.D ℂ 2,
        WeylAlgebra.X ℂ 3 } := by
  rfl

private noncomputable def idealKlN2 (l : ℕ) :
    Submodule (WeylAlgebra ℂ (Fin 4)) (WeylAlgebra ℂ (Fin 4)) :=
  Submodule.span (WeylAlgebra ℂ (Fin 4))
    { WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0 - (l : ℂ) • 1,
      WeylAlgebra.D ℂ 0 ^ (l + 1),
      WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 - (l : ℂ) • 1,
      WeylAlgebra.D ℂ 1 ^ (l + 1),
      WeylAlgebra.D ℂ 2,
      WeylAlgebra.D ℂ 3 }

private lemma partialFourier24_mem_idealKlN2_iff (l : ℕ) (P : WeylAlgebra ℂ (Fin 4)) :
    partialFourier24 P ∈ idealKlN2 l ↔ P ∈ idealI1N2 l := by
  have heuler1 : partialFourier24
      (WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 + ((l + 1 : ℕ) : ℂ) • 1) =
      -(WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 - (l : ℂ) • 1) := by
    simp only [map_add, map_mul, map_smul, map_one, partialFourier24_X, partialFourier24_D,
      Nat.cast_add, Nat.cast_one, true_or, ↓reduceIte, mul_neg, WeylAlgebra.D_mul_X_self,
      add_smul, one_smul]
    abel
  have heuler1_symm : partialFourier24.symm
      (WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 - (l : ℂ) • 1) =
      -(WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 + ((l + 1 : ℕ) : ℂ) • 1) := by
    simp only [map_sub, map_mul, map_smul, map_one, partialFourier24_symm_X,
      partialFourier24_symm_D, Nat.cast_add, Nat.cast_one, true_or, ↓reduceIte, neg_mul,
      WeylAlgebra.D_mul_X_self, add_smul, one_smul]
    abel
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsym : ∀ Q ∈ idealKlN2 l, partialFourier24.symm Q ∈ idealI1N2 l := by
      intro Q hQ
      refine Submodule.span_induction (p := fun u _ ↦ partialFourier24.symm u ∈ idealI1N2 l)
        ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
        (fun a b _ hb ↦ by
          change partialFourier24.symm (a * b) ∈ idealI1N2 l
          rw [map_mul]; exact (idealI1N2 l).smul_mem _ hb) hQ
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
      · simp only [map_sub, map_mul, map_smul, map_one, partialFourier24_symm_X,
          partialFourier24_symm_D]; exact Submodule.subset_span (by simp)
      · simp only [map_pow, partialFourier24_symm_D]; exact Submodule.subset_span (by simp)
      · rw [heuler1_symm, neg_mem_iff]; exact Submodule.subset_span (by simp)
      · simp only [map_pow, partialFourier24_symm_D]; exact Submodule.subset_span (by simp)
      · simp only [partialFourier24_symm_D]; exact Submodule.subset_span (by simp)
      · simp only [partialFourier24_symm_D]; exact Submodule.subset_span (by simp)
    simpa using hsym (partialFourier24 P) h
  · refine Submodule.span_induction (p := fun u _ ↦ partialFourier24 u ∈ idealKlN2 l)
      ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun a b _ hb ↦ by
        change partialFourier24 (a * b) ∈ idealKlN2 l
        rw [map_mul]; exact (idealKlN2 l).smul_mem _ hb) h
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · simp only [map_sub, map_mul, map_smul, map_one, partialFourier24_X, partialFourier24_D]
      exact Submodule.subset_span (by simp)
    · simp only [map_pow, partialFourier24_D]; exact Submodule.subset_span (by simp)
    · rw [heuler1, neg_mem_iff]; exact Submodule.subset_span (by simp)
    · simp only [map_pow, partialFourier24_X]; exact Submodule.subset_span (by simp)
    · simp only [partialFourier24_D]; exact Submodule.subset_span (by simp)
    · simp only [partialFourier24_X]; exact Submodule.subset_span (by simp)

private lemma moduleBYXN2SemilinearEquiv_sectionTlN2 (l : ℕ) :
    moduleBYXN2SemilinearEquiv (sectionTlN2 l) =
      MvPolynomial.monomial (Finsupp.single 0 l + Finsupp.single 1 l) ((-1 : ℂ) ^ l) := by
  rw [sectionTlN2_def, moduleBYXN2SemilinearEquiv.map_smulₛₗ,
    moduleBYXN2SemilinearEquiv_delta24]
  change partialFourier24 ((WeylAlgebra.X ℂ (0 : Fin 4) * WeylAlgebra.D ℂ 1) ^ l) •
    (1 : MvPolynomial (Fin 4) ℂ) = _
  have hstep : partialFourier24 (WeylAlgebra.X ℂ (0 : Fin 4) * WeylAlgebra.D ℂ 1) =
      WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) (-(MvPolynomial.X 0 * MvPolynomial.X 1)) := by
    simp [map_mul]
  rw [map_pow, hstep, ← map_pow, WeylAlgebra.ofMvPolynomialX_smul, mul_one,
    neg_eq_neg_one_mul, mul_pow, mul_pow, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
    show ((-1 : MvPolynomial (Fin 4) ℂ) ^ l) = MvPolynomial.C ((-1 : ℂ) ^ l) by
      rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, ← map_pow], MvPolynomial.C_mul_monomial,
    mul_one]

/-- Every section $T_l$ ($l \in \mathbb{N}$) is nonzero in $\mathcal{B}_{Y|X}$. -/
theorem sectionTlN2_ne_zero (l : ℕ) : sectionTlN2 l ≠ 0 := by
  intro h0; have heq := congrArg moduleBYXN2SemilinearEquiv h0
  rw [moduleBYXN2SemilinearEquiv_sectionTlN2, map_zero, MvPolynomial.monomial_eq_zero] at heq
  exact pow_ne_zero l (by norm_num) heq

private lemma D_pow_mul_euler_sub (i : Fin 4) (l m : ℕ) :
    WeylAlgebra.D ℂ i ^ m * (WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i - (l : ℂ) • 1) =
      WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i ^ (m + 1) -
        ((l : ℂ) - (m : ℂ)) • WeylAlgebra.D ℂ i ^ m := by
  cases m with
  | zero => simp
  | succ r =>
    calc
      WeylAlgebra.D ℂ i ^ (r + 1) * (WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i - (l : ℂ) • 1)
        = (WeylAlgebra.D ℂ i ^ (r + 1) * WeylAlgebra.X ℂ i) * WeylAlgebra.D ℂ i -
            (l : ℂ) • WeylAlgebra.D ℂ i ^ (r + 1) := by
          rw [mul_sub, mul_smul_comm, mul_one, mul_assoc]
      _ = WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i ^ (r + 2) +
            ((r + 1 : ℕ) : ℂ) • WeylAlgebra.D ℂ i ^ (r + 1) -
            (l : ℂ) • WeylAlgebra.D ℂ i ^ (r + 1) := by
          rw [WeylAlgebra.D_pow_mul_X_self i (r + 1), Nat.add_sub_cancel, add_mul, mul_assoc,
            ← pow_succ, smul_mul_assoc, ← pow_succ, ← Nat.cast_smul_eq_nsmul ℂ (r + 1)]
      _ = WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i ^ (r + 2) -
            ((l : ℂ) - ((r + 1 : ℕ) : ℂ)) • WeylAlgebra.D ℂ i ^ (r + 1) := by
          rw [sub_smul]; abel

private lemma exists_X_pow_mul_D_pow_mod_idealKlN2 (l : ℕ) {i : Fin 4}
    (hi : i = 0 ∨ i = 1) (m : ℕ) :
    ∃ c : ℂ, WeylAlgebra.D ℂ i ^ m -
      c • (WeylAlgebra.X ℂ i ^ (l - m) * WeylAlgebra.D ℂ i ^ l) ∈ idealKlN2 l := by
  have heuler_mem : WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i - (l : ℂ) • 1 ∈ idealKlN2 l := by
    rcases hi with rfl | rfl <;> exact Submodule.subset_span (by simp)
  have hpow_mem : WeylAlgebra.D ℂ i ^ (l + 1) ∈ idealKlN2 l := by
    rcases hi with rfl | rfl <;> exact Submodule.subset_span (by simp)
  rcases lt_or_ge l m with hlt | hle
  · refine ⟨0, ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    rw [zero_smul, sub_zero, Nat.add_comm (l + 1) k, pow_add]
    exact (idealKlN2 l).smul_mem _ hpow_mem
  · have haux : ∀ d ≤ l, ∃ c : ℂ, WeylAlgebra.D ℂ i ^ (l - d) -
        c • (WeylAlgebra.X ℂ i ^ d * WeylAlgebra.D ℂ i ^ l) ∈ idealKlN2 l := by
      intro d; induction d with
      | zero => intro _; exact ⟨1, by simp⟩
      | succ d ih =>
        intro hdl; obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hdl)
        have hrel := (idealKlN2 l).smul_mem (WeylAlgebra.D ℂ i ^ (l - (d + 1))) heuler_mem
        rw [smul_eq_mul, D_pow_mul_euler_sub, show l - (d + 1) + 1 = l - d by omega] at hrel
        set μ : ℂ := (l : ℂ) - ((l - (d + 1) : ℕ) : ℂ)
        have hμ_ne : μ ≠ 0 := fun h0 ↦ Nat.ne_of_lt (by omega : l - (d + 1) < l)
          (Nat.cast_injective (sub_eq_zero.mp h0)).symm
        have hstep1 : WeylAlgebra.D ℂ i ^ (l - (d + 1)) -
            μ⁻¹ • (WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i ^ (l - d)) ∈ idealKlN2 l := by
          have hsm := (idealKlN2 l).smul_mem (algebraMap ℂ (WeylAlgebra ℂ (Fin 4)) (-μ⁻¹)) hrel
          rwa [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, neg_smul, smul_sub,
            smul_smul, inv_mul_cancel₀ hμ_ne, one_smul, neg_sub] at hsm
        have hstep2 := (idealKlN2 l).smul_mem (μ⁻¹ • WeylAlgebra.X ℂ i) hc
        refine ⟨c * μ⁻¹, ?_⟩; convert add_mem hstep1 hstep2 using 1
        change _ = _ + (μ⁻¹ • WeylAlgebra.X ℂ i) * _
        rw [Nat.add_comm d 1, pow_add, pow_one, mul_sub, smul_mul_assoc, mul_smul_comm,
          smul_mul_assoc, smul_smul]; simp only [mul_assoc]; abel
    obtain ⟨c, hc⟩ := haux (l - m) (Nat.sub_le l m)
    rw [Nat.sub_sub_self hle] at hc; exact ⟨c, hc⟩

private lemma DMonomial_mod_idealKlN2 (l : ℕ) (β : Fin 4 →₀ ℕ) :
    ∃ p : MvPolynomial (Fin 4) ℂ, WeylAlgebra.DMonomial ℂ β -
      WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) p *
        (WeylAlgebra.D ℂ 0 ^ l * WeylAlgebra.D ℂ 1 ^ l) ∈ idealKlN2 l := by
  have hDM : WeylAlgebra.DMonomial ℂ β =
      WeylAlgebra.D ℂ 0 ^ β 0 * WeylAlgebra.D ℂ 1 ^ β 1 *
        WeylAlgebra.D ℂ 2 ^ β 2 * WeylAlgebra.D ℂ 3 ^ β 3 := by
    have hβ_eq : β = Finsupp.single 0 (β 0) + Finsupp.single 1 (β 1) +
        Finsupp.single 2 (β 2) + Finsupp.single 3 (β 3) := by ext j; fin_cases j <;> simp
    conv_lhs => rw [hβ_eq]
    simp only [WeylAlgebra.DMonomial_add, WeylAlgebra.DMonomial_single]
  by_cases h3 : β 3 ≠ 0
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h3
    refine ⟨0, ?_⟩
    rw [map_zero, zero_mul, sub_zero, hDM, hk, pow_succ, ← mul_assoc]
    exact (idealKlN2 l).smul_mem _ (Submodule.subset_span (by simp))
  · push Not at h3; by_cases h2 : β 2 ≠ 0
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h2
      refine ⟨0, ?_⟩
      rw [map_zero, zero_mul, sub_zero, hDM, h3, pow_zero, mul_one, hk, pow_succ, ← mul_assoc]
      exact (idealKlN2 l).smul_mem _ (Submodule.subset_span (by simp))
    · push Not at h2; rw [hDM, h2, h3, pow_zero, pow_zero, mul_one, mul_one]
      obtain ⟨c₀, hc₀⟩ := exists_X_pow_mul_D_pow_mod_idealKlN2 l (Or.inl rfl) (β 0)
      obtain ⟨c₁, hc₁⟩ := exists_X_pow_mul_D_pow_mod_idealKlN2 l (Or.inr rfl) (β 1)
      have hm1 := (idealKlN2 l).smul_mem (WeylAlgebra.D ℂ (0 : Fin 4) ^ β 0) hc₁
      have hm2 := (idealKlN2 l).smul_mem
        (c₁ • (WeylAlgebra.X ℂ (1 : Fin 4) ^ (l - β 1) * WeylAlgebra.D ℂ 1 ^ l)) hc₀
      have hcomm_D0_X1 : Commute (WeylAlgebra.D ℂ (0 : Fin 4) ^ β 0)
          (WeylAlgebra.X ℂ 1 ^ (l - β 1) * WeylAlgebra.D ℂ 1 ^ l) :=
        (((WeylAlgebra.commute_D_X_of_ne (k := ℂ)
          (by decide : (0 : Fin 4) ≠ 1)).pow_left (β 0)).pow_right (l - β 1)).mul_right
          (((WeylAlgebra.commute_D (k := ℂ) (0 : Fin 4) 1).pow_left (β 0)).pow_right l)
      have hcomm_D1_X0 :
          Commute (WeylAlgebra.D ℂ (1 : Fin 4) ^ l) (WeylAlgebra.X ℂ 0 ^ (l - β 0)) :=
        ((WeylAlgebra.commute_D_X_of_ne (k := ℂ)
          (by decide : (1 : Fin 4) ≠ 0)).pow_left l).pow_right _
      refine ⟨(c₀ * c₁) • (MvPolynomial.X 0 ^ (l - β 0) * MvPolynomial.X 1 ^ (l - β 1)), ?_⟩
      rw [show WeylAlgebra.ofMvPolynomialX ℂ (Fin 4)
          ((c₀ * c₁) • (MvPolynomial.X 0 ^ (l - β 0) * MvPolynomial.X 1 ^ (l - β 1))) =
          (c₀ * c₁) • (WeylAlgebra.X ℂ (0 : Fin 4) ^ (l - β 0) * WeylAlgebra.X ℂ 1 ^ (l - β 1)) by
        simp [map_smul, map_mul, map_pow]]
      convert add_mem hm1 hm2 using 1
      change _ = WeylAlgebra.D ℂ 0 ^ β 0 *
          (WeylAlgebra.D ℂ 1 ^ β 1 -
            c₁ • (WeylAlgebra.X ℂ 1 ^ (l - β 1) * WeylAlgebra.D ℂ 1 ^ l)) +
        (c₁ • (WeylAlgebra.X ℂ 1 ^ (l - β 1) * WeylAlgebra.D ℂ 1 ^ l)) *
          (WeylAlgebra.D ℂ 0 ^ β 0 - c₀ • (WeylAlgebra.X ℂ 0 ^ (l - β 0) * WeylAlgebra.D ℂ 0 ^ l))
      rw [mul_sub, mul_sub, mul_smul_comm, hcomm_D0_X1.eq, mul_smul_comm]
      repeat rw [smul_mul_assoc]
      rw [smul_smul]
      have hmid : WeylAlgebra.X ℂ (1 : Fin 4) ^ (l - β 1) * WeylAlgebra.D ℂ 1 ^ l *
          (WeylAlgebra.X ℂ 0 ^ (l - β 0) * WeylAlgebra.D ℂ 0 ^ l) =
          WeylAlgebra.X ℂ 0 ^ (l - β 0) * WeylAlgebra.X ℂ 1 ^ (l - β 1) *
            (WeylAlgebra.D ℂ 0 ^ l * WeylAlgebra.D ℂ 1 ^ l) := by
        rw [mul_assoc (WeylAlgebra.X ℂ 1 ^ (l - β 1)),
          ← mul_assoc (WeylAlgebra.D ℂ 1 ^ l), hcomm_D1_X0.eq,
          mul_assoc (WeylAlgebra.X ℂ 0 ^ (l - β 0)), ← mul_assoc,
          (((WeylAlgebra.commute_X (k := ℂ) (1 : Fin 4) 0).pow_left _).pow_right _).eq,
          (((WeylAlgebra.commute_D (k := ℂ) (1 : Fin 4) 0).pow_left _).pow_right _).eq]
      rw [hmid]; abel

private lemma idealKlN2_annihilates_monomial (l : ℕ) {Q : WeylAlgebra ℂ (Fin 4)}
    (hQ : Q ∈ idealKlN2 l) :
    Q • (MvPolynomial.monomial (Finsupp.single 0 l + Finsupp.single 1 l) ((-1 : ℂ) ^ l) :
      MvPolynomial (Fin 4) ℂ) = 0 := by
  set α := Finsupp.single (0 : Fin 4) l + Finsupp.single 1 l
  set f : MvPolynomial (Fin 4) ℂ := MvPolynomial.monomial α ((-1 : ℂ) ^ l)
  refine Submodule.span_induction (p := fun u _ ↦ u • f = 0) ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [add_smul, hx, hy, add_zero])
    (fun a _ _ hx ↦ by rw [smul_eq_mul, mul_smul, hx, smul_zero]) hQ
  have hpderiv (i : Fin 4) : MvPolynomial.pderiv i f =
      if i = 0 ∨ i = 1 then
        (l : ℂ) • MvPolynomial.monomial (α - Finsupp.single i 1) ((-1 : ℂ) ^ l)
      else 0 := by
    rw [MvPolynomial.pderiv_monomial]
    fin_cases i <;> simp [α, MvPolynomial.smul_monomial, mul_comm]
  have heuler (i : Fin 4) (hi : i = 0 ∨ i = 1) :
      (WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i - (l : ℂ) • 1) • f = 0 := by
    rw [sub_smul, mul_smul, smul_assoc, one_smul, WeylAlgebra.D_smul_mvPolynomial, hpderiv i]
    simp only [hi, ↓reduceIte, WeylAlgebra.X_smul_mvPolynomial]
    cases l with
    | zero => simp
    | succ m =>
      have hsub : α - Finsupp.single i 1 + Finsupp.single i 1 = α :=
        tsub_add_cancel_of_le fun j ↦ by rcases hi with rfl | rfl <;> fin_cases j <;> simp [α]
      rw [MvPolynomial.X, mul_smul_comm, MvPolynomial.monomial_mul_monomial, one_mul,
        add_comm (Finsupp.single i 1), hsub, sub_self]
  have hpow (i : Fin 4) (hi : i = 0 ∨ i = 1) : (WeylAlgebra.D ℂ i ^ (l + 1)) • f = 0 := by
    change WeylAlgebra.toPolynomialEndAlgHom ℂ (Fin 4) (WeylAlgebra.D ℂ i ^ (l + 1)) f = 0
    rw [← WeylAlgebra.DMonomial_single, WeylAlgebra.toPolynomialEndAlgHom_DMonomial,
      MvPolynomial.weylPderivMonomial_monomial_of_not_le]
    intro hle; have hi' := hle i; rcases hi with rfl | rfl <;> simp [α] at hi'
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact heuler 0 (Or.inl rfl)
  · exact hpow 0 (Or.inl rfl)
  · exact heuler 1 (Or.inr rfl)
  · exact hpow 1 (Or.inr rfl)
  · rw [WeylAlgebra.D_smul_mvPolynomial, hpderiv 2]; simp
  · rw [WeylAlgebra.D_smul_mvPolynomial, hpderiv 3]; simp

/-- The annihilator of $T_l = (z_1 \partial_2)^l \delta(z_2, z_4) \in \mathcal{B}_{Y|X}$ in
`WeylAlgebra ℂ (Fin 4)` is the left ideal `idealI1N2 l`. -/
theorem annihilator_sectionTlN2 (l : ℕ) :
    {P : WeylAlgebra ℂ (Fin 4) | P • sectionTlN2 l = 0} = (idealI1N2 l : Set _) := by
  ext P
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  rw [← partialFourier24_mem_idealKlN2_iff l P,
    ← moduleBYXN2SemilinearEquiv.map_eq_zero_iff,
    moduleBYXN2SemilinearEquiv.map_smulₛₗ,
    moduleBYXN2SemilinearEquiv_sectionTlN2]
  change partialFourier24 P • _ = 0 ↔ _
  set α := Finsupp.single (0 : Fin 4) l + Finsupp.single 1 l
  set f : MvPolynomial (Fin 4) ℂ := MvPolynomial.monomial α ((-1 : ℂ) ^ l)
  refine ⟨fun hQf ↦ ?_, fun hQ ↦ idealKlN2_annihilates_monomial l hQ⟩
  obtain ⟨c, hc⟩ := WeylAlgebra.pbwLinearMap_surjective ℂ (Fin 4) (partialFourier24 P)
  rw [← hc] at hQf ⊢
  have hex_q : ∃ q : MvPolynomial (Fin 4) ℂ,
      WeylAlgebra.pbwLinearMap ℂ (Fin 4) c -
        WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) q *
          (WeylAlgebra.D ℂ 0 ^ l * WeylAlgebra.D ℂ 1 ^ l) ∈ idealKlN2 l := by
    rw [c.as_sum, map_sum]
    choose p hp using DMonomial_mod_idealKlN2 l
    refine ⟨∑ β ∈ c.support, c.coeff β * p β, ?_⟩
    rw [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_mem fun β _ ↦ ?_
    rw [WeylAlgebra.pbwLinearMap_monomial, map_mul, mul_assoc, ← mul_sub]
    exact (idealKlN2 l).smul_mem _ (hp β)
  rcases hex_q with ⟨q, hq_mem⟩
  have hrem_zero : (WeylAlgebra.ofMvPolynomialX ℂ (Fin 4) q *
      (WeylAlgebra.D ℂ 0 ^ l * WeylAlgebra.D ℂ 1 ^ l)) • f = 0 := by
    have h1 := idealKlN2_annihilates_monomial l hq_mem
    rwa [sub_smul, hQf, zero_sub, neg_eq_zero] at h1
  have hDf : (WeylAlgebra.D ℂ (0 : Fin 4) ^ l * WeylAlgebra.D ℂ 1 ^ l) • f =
      MvPolynomial.C ((-1 : ℂ) ^ l * ∏ i ∈ α.support, ((α i).factorial : ℂ)) := by
    rw [show WeylAlgebra.D ℂ (0 : Fin 4) ^ l * WeylAlgebra.D ℂ 1 ^ l =
        WeylAlgebra.DMonomial ℂ α by
      simp [α, WeylAlgebra.DMonomial_add, WeylAlgebra.DMonomial_single]]
    change WeylAlgebra.toPolynomialEndAlgHom ℂ (Fin 4) (WeylAlgebra.DMonomial ℂ α) f = _
    rw [WeylAlgebra.toPolynomialEndAlgHom_DMonomial,
      MvPolynomial.weylPderivMonomial_monomial_self]
  rw [mul_smul, hDf, WeylAlgebra.ofMvPolynomialX_smul, mul_comm, MvPolynomial.C_mul'] at hrem_zero
  have hκ_ne : (-1 : ℂ) ^ l * ∏ i ∈ α.support, ((α i).factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero l (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hq0 : q = 0 := (smul_eq_zero.mp hrem_zero).resolve_left hκ_ne
  rwa [hq0, map_zero, zero_mul, sub_zero] at hq_mem

/-- Kernel characterization of the orbital map $P \mapsto P \cdot T_l$ from
`WeylAlgebra ℂ (Fin 4)` to `moduleBYXN2`. -/
theorem ker_toSpanSingleton_sectionTlN2 (l : ℕ) :
    LinearMap.ker
      (LinearMap.toSpanSingleton (WeylAlgebra ℂ (Fin 4)) moduleBYXN2 (sectionTlN2 l)) =
      idealI1N2 l := by
  ext P; exact Set.ext_iff.mp (annihilator_sectionTlN2 l) P

/-! ### Quotient $\mathcal{D}$-modules $\mathcal{M}_{1l}, \mathcal{M}_3$ and Lagrange map -/

/-- Left ideal $\mathcal{I}_3 \subset \mathcal{D}$ generated by
$z_1 \partial_1 + z_2 \partial_2 + 1$, $\partial_3$, and $z_4$. -/
noncomputable def idealI3N2 :
    Submodule (WeylAlgebra ℂ (Fin 4)) (WeylAlgebra ℂ (Fin 4)) :=
  Submodule.span (WeylAlgebra ℂ (Fin 4))
    { WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0 + WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 + 1,
      WeylAlgebra.D ℂ 2, WeylAlgebra.X ℂ 3 }

/-- Unfolding of `idealI3N2`. -/
theorem idealI3N2_def :
    idealI3N2 = Submodule.span (WeylAlgebra ℂ (Fin 4))
      { WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0 + WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 + 1,
        WeylAlgebra.D ℂ 2, WeylAlgebra.X ℂ 3 } := by rfl

/-- Quotient left $\mathcal{D}$-module $\mathcal{M}_{1l} = \mathcal{D} / \mathcal{I}_{1l}$. -/
abbrev moduleM1N2 (l : ℕ) : Type := WeylAlgebra ℂ (Fin 4) ⧸ idealI1N2 l

/-- Quotient left $\mathcal{D}$-module $\mathcal{M}_3 = \mathcal{D} / \mathcal{I}_3$. -/
abbrev moduleM3N2 : Type := WeylAlgebra ℂ (Fin 4) ⧸ idealI3N2

private noncomputable def sectionTlOrbitalMap (l : ℕ) :
    WeylAlgebra ℂ (Fin 4) →ₗ[WeylAlgebra ℂ (Fin 4)] moduleBYXN2 :=
  LinearMap.toSpanSingleton (WeylAlgebra ℂ (Fin 4)) moduleBYXN2 (sectionTlN2 l)

private lemma sectionTlOrbitalMap_surjective (l : ℕ) :
    Function.Surjective (sectionTlOrbitalMap l) := by
  rw [← LinearMap.range_eq_top]
  have hne : LinearMap.range (sectionTlOrbitalMap l) ≠ ⊥ := by
    intro hbot
    have h1 : sectionTlOrbitalMap l 1 ∈
        (⊥ : Submodule (WeylAlgebra ℂ (Fin 4)) moduleBYXN2) := by
      rw [← hbot]; exact ⟨1, rfl⟩
    rw [Submodule.mem_bot] at h1
    exact sectionTlN2_ne_zero l (by simpa [sectionTlOrbitalMap] using h1)
  exact (eq_bot_or_eq_top (LinearMap.range (sectionTlOrbitalMap l))).resolve_left hne

/-- $\mathcal{D}$-module isomorphism $\mathcal{M}_{1l} \simeq \mathcal{B}_{Y|X}$ sending $[P]$ to
$P \cdot (z_1 \partial_2)^l \delta(z_2, z_4)$. -/
noncomputable def moduleM1N2EquivBYX (l : ℕ) :
    moduleM1N2 l ≃ₗ[WeylAlgebra ℂ (Fin 4)] moduleBYXN2 :=
  (Submodule.quotEquivOfEq (idealI1N2 l) (LinearMap.ker (sectionTlOrbitalMap l))
    (ker_toSpanSingleton_sectionTlN2 l).symm).trans
    ((sectionTlOrbitalMap l).quotKerEquivOfSurjective (sectionTlOrbitalMap_surjective l))

@[simp]
theorem moduleM1N2EquivBYX_mk (l : ℕ) (P : WeylAlgebra ℂ (Fin 4)) :
    moduleM1N2EquivBYX l (Submodule.Quotient.mk P) = P • sectionTlN2 l := by
  simp only [moduleM1N2EquivBYX, LinearEquiv.trans_apply]; rfl

/-- Every quotient $\mathcal{M}_{1l} = \mathcal{D}/\mathcal{I}_{1l}$ is a simple left
`WeylAlgebra ℂ (Fin 4)`-module. -/
scoped instance instIsSimpleModuleM1N2 (l : ℕ) :
    IsSimpleModule (WeylAlgebra ℂ (Fin 4)) (moduleM1N2 l) := by
  have h := instIsSimpleModuleBYXN2; rw [isSimpleModule_iff] at h ⊢
  exact OrderIso.isSimpleOrder (Submodule.orderIsoMapComap (moduleM1N2EquivBYX l))

/-- Every quotient $\mathcal{M}_{1l} = \mathcal{D}/\mathcal{I}_{1l}$ is a holonomic left
`WeylAlgebra ℂ (Fin 4)`-module. -/
theorem isHolonomic_moduleM1N2 (l : ℕ) : WeylAlgebra.IsHolonomic ℂ (Fin 4) (moduleM1N2 l) := by
  exact isHolonomic_moduleBYXN2.of_injective (moduleM1N2EquivBYX l).injective

/-- Inclusion $\mathcal{I}_3 \le \mathcal{I}_{1l}$ for every $l \in \mathbb{N}$. -/
theorem idealI3N2_le_idealI1N2 (l : ℕ) : idealI3N2 ≤ idealI1N2 l := by
  rw [idealI3N2_def, Submodule.span_le]
  rintro _ (rfl | rfl | rfl) <;> rw [SetLike.mem_coe]
  · have h1 : WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0 - (l : ℂ) • 1 ∈ idealI1N2 l :=
      Submodule.subset_span (by simp)
    have h2 : WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 + ((l + 1 : ℕ) : ℂ) • 1 ∈ idealI1N2 l :=
      Submodule.subset_span (by simp)
    convert add_mem h1 h2 using 1
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

/-- Surjectivity of the natural $\mathcal{D}$-module quotient homomorphism
$\mathcal{M}_3 \to \mathcal{M}_{1l}$ for every $l \in \mathbb{N}$. -/
theorem surjective_quotientMap_M3_to_M1 (l : ℕ) :
    Function.Surjective (Submodule.factor (idealI3N2_le_idealI1N2 l)) := by
  exact Submodule.factor_surjective (idealI3N2_le_idealI1N2 l)

/-- Natural $\mathcal{D}$-module homomorphism
$\mathcal{M}_3 \to \bigoplus_{l=0}^L \mathcal{M}_{1l}$ sending
$[P] \mapsto ([P])_{0 \le l \le L}$. -/
noncomputable def quotientMapM3ToDirectSum (L : ℕ) :
    moduleM3N2 →ₗ[WeylAlgebra ℂ (Fin 4)] ((l : Fin (L + 1)) → moduleM1N2 l.val) :=
  LinearMap.pi fun l : Fin (L + 1) ↦ Submodule.factor (idealI3N2_le_idealI1N2 l.val)

@[simp]
theorem quotientMapM3ToDirectSum_mk (L : ℕ) (P : WeylAlgebra ℂ (Fin 4)) (l : Fin (L + 1)) :
    quotientMapM3ToDirectSum L (Submodule.Quotient.mk P) l = Submodule.Quotient.mk P := by rfl

/-- Surjectivity of the natural $\mathcal{D}$-module homomorphism
$\mathcal{M}_3 \to \bigoplus_{l=0}^L \mathcal{M}_{1l}$ for every $L \in \mathbb{N}$, proved via
Lagrange interpolation in $z_1 \partial_1$. -/
theorem surjective_quotientMapM3ToDirectSum (L : ℕ) :
    Function.Surjective (quotientMapM3ToDirectSum L) := by
  intro v
  choose P hP using fun l : Fin (L + 1) ↦ Submodule.Quotient.mk_surjective (idealI1N2 l.val) (v l)
  set θ₀ : WeylAlgebra ℂ (Fin 4) := WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0
  have haeval_mod : ∀ (p : ℂ[X]) (m : ℕ),
      Polynomial.aeval θ₀ p - (p.eval (m : ℂ)) • 1 ∈ idealI1N2 m := by
    intro p m
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (by simp :
      (p - Polynomial.C (p.eval (m : ℂ))).IsRoot (m : ℂ))
    have hmul : q * (Polynomial.X - Polynomial.C (m : ℂ)) =
        p - Polynomial.C (p.eval (m : ℂ)) := by rw [mul_comm]; exact hq.symm
    have happ := congrArg (Polynomial.aeval θ₀) hmul
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_sub, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at happ
    rw [← happ]
    exact (idealI1N2 m).smul_mem (Polynomial.aeval θ₀ q) (Submodule.subset_span (by simp [θ₀]))
  let lagrangePoly (l : Fin (L + 1)) : ℂ[X] :=
    ∏ k ∈ Finset.univ.erase l,
      Polynomial.C (((l.val : ℂ) - (k.val : ℂ))⁻¹) * (Polynomial.X - Polynomial.C (k.val : ℂ))
  have heval_lagrange : ∀ l m : Fin (L + 1),
      (lagrangePoly l).eval (m.val : ℂ) = if l = m then 1 else 0 := by
    intro l m; rw [← Polynomial.coe_evalRingHom]
    simp only [lagrangePoly, map_prod, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    split_ifs with hlm
    · subst hlm
      refine Finset.prod_eq_one fun k hk ↦ inv_mul_cancel₀ ?_
      exact sub_ne_zero.mpr (Nat.cast_injective.ne
        (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk).symm))
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hlm, Finset.mem_univ m⟩) (by simp)
  refine ⟨Submodule.Quotient.mk
    (∑ l : Fin (L + 1), P l * Polynomial.aeval θ₀ (lagrangePoly l)), ?_⟩
  ext m; rw [quotientMapM3ToDirectSum_mk, ← hP m, Submodule.Quotient.eq]
  have hsum_eq : P m = ∑ l : Fin (L + 1), P l * ((if l = m then (1 : ℂ) else 0) • 1) := by
    rw [Finset.sum_eq_single m (fun l _ hlm ↦ by simp [hlm])
      (fun hnot ↦ absurd (Finset.mem_univ m) hnot)]; simp
  conv_rhs => rw [hsum_eq]
  rw [← Finset.sum_sub_distrib]; refine sum_mem fun l _ ↦ ?_
  rw [← mul_sub, ← heval_lagrange l m]
  exact (idealI1N2 m.val).smul_mem (P l) (haeval_mod (lagrangePoly l) m.val)

/-- The $\mathcal{D}$-module $\mathcal{M}_3 = \mathcal{D}/\mathcal{I}_3$ is not holonomic (it has
quotients of arbitrarily large length $\bigoplus_{l=0}^L \mathcal{M}_{1l}$, violating the Artinian
property of holonomic $\mathcal{D}$-modules). -/
theorem not_isHolonomic_moduleM3N2 : ¬ WeylAlgebra.IsHolonomic ℂ (Fin 4) moduleM3N2 := by
  intro hhol
  have hart : IsArtinian (WeylAlgebra ℂ (Fin 4)) moduleM3N2 := hhol.isArtinian
  let N (L : ℕ) : Submodule (WeylAlgebra ℂ (Fin 4)) moduleM3N2 :=
    LinearMap.ker (quotientMapM3ToDirectSum L)
  have hlt : ∀ L : ℕ, N (L + 1) < N L := by
    intro L
    have hle : N (L + 1) ≤ N L := fun x hx ↦ by
      obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective idealI3N2 x
      rw [LinearMap.mem_ker] at hx ⊢; ext l; exact congrFun hx l.castSucc
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    let target : (l : Fin (L + 2)) → moduleM1N2 l.val := fun l ↦
      if l = Fin.last (L + 1) then Submodule.Quotient.mk 1 else 0
    obtain ⟨x, hx⟩ := surjective_quotientMapM3ToDirectSum (L + 1) target
    have hx_NL : x ∈ N L := by
      obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective idealI3N2 x
      rw [LinearMap.mem_ker]; ext l; have hval := congrFun hx l.castSucc
      simp only [quotientMapM3ToDirectSum_mk, Fin.val_castSucc] at hval ⊢
      simpa [target, Fin.castSucc_ne_last] using hval
    have hx_NL1 : x ∈ N (L + 1) := heq ▸ hx_NL
    rw [LinearMap.mem_ker] at hx_NL1
    have hlast := congrFun (hx.symm.trans hx_NL1) (Fin.last (L + 1))
    simp only [target, ↓reduceIte, Pi.zero_apply] at hlast
    have hsec := congrArg (moduleM1N2EquivBYX (L + 1)) hlast
    rw [moduleM1N2EquivBYX_mk, one_smul, map_zero] at hsec
    exact sectionTlN2_ne_zero (L + 1) hsec
  obtain ⟨_, ⟨L₀, rfl⟩, hmin⟩ := WellFounded.has_min hart (Set.range N) ⟨N 0, 0, rfl⟩
  exact hmin (N (L₀ + 1)) ⟨L₀ + 1, rfl⟩ (hlt L₀)

end Papers.arxiv_2402_17340
