module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler J. Evans, Alice Fialowski, Yong Yang,
   "On the cohomology of restricted Heisenberg Lie algebras", arXiv:2402.14249,
   https://arxiv.org/abs/2402.14249, DOI: https://doi.org/10.1016/j.laa.2024.06.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Lie.RestrictedCohomology
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2402_14249.Defs
public import Papers.arxiv_2402_14249.ErrataCounterexamples
public import Papers.arxiv_2402_14249.Swap

import PaperLib.Algebra.Lie.SchurMultiplier.HeisenbergCohomology
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_14249.Transport

/-!
# Restricted Cohomology `H^q_*(h_m^λ)` for `q = 1, 2` (`arXiv:2402.14249`)

Formalization of Section 4 of Evans--Fialowski--Yang (`arXiv:2402.14249`) (building on
`Papers.arxiv_2402_14249.OrdinaryCohomology` for Lemma 3.1 /  and
`Papers.arxiv_2402_14249.Transport` for ordinary cohomology transport): the derived subalgebra and
`[p]`-span inclusion, the isomorphism
`H^1_*(h_m^λ) ≃ H^1(h_m^λ)` and decoupled exact sequence, explicit formulas for the connecting
homomorphism `Δ` in odd characteristic and characteristic `2`, vanishing of `Δ` and the short exact
sequence for `m ≥ 2`, canonical compatible maps `\widetilde{e^{s,t}}`, the repaired main theorem
giving the dimension `2m^2 + m` and explicit basis of `H^2_*(h_m^λ)` for `m ≥ 2`, and the
dimension counterexample `dim H^2_*(h_1^0(3)) = 5 ≠ 3` at `m = 1`, all proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2402_14249.derivedSeries_one_heisenberg`,
  `Papers.arxiv_2402_14249.pSpan_le_derivedSeries_heisenberg`,
  `Papers.arxiv_2402_14249.firstInclusionEquiv_heisenberg`,
  `Papers.arxiv_2402_14249.heisenbergH1Basis`,
  `Papers.arxiv_2402_14249.heisenbergH1StarBasis`,
  `Papers.arxiv_2402_14249.finrank_restrictedFirstCohomology_heisenberg`,
  `Papers.arxiv_2402_14249.decoupled_exact_heisenberg`,
  `Papers.arxiv_2402_14249.finrank_range_frobeniusToSecond_heisenberg`,
  `Papers.arxiv_2402_14249.rangeFrobeniusToSecondBasis_heisenberg`:
  `H^1_* = H^1`, explicit bases, and the decoupled exact sequence for `h_m^λ`.
* `Papers.arxiv_2402_14249.connectingDelta_formula_of_two_lt`,
  `Papers.arxiv_2402_14249.connectingDelta_formula_char_two`,
  `Papers.arxiv_2402_14249.twoCocycle_apply_eCenter_eq_zero`,
  `Papers.arxiv_2402_14249.connectingDelta_eq_zero_heisenberg`,
  `Papers.arxiv_2402_14249.short_exact_heisenberg`:
  explicit connecting-homomorphism formulas and vanishing of `Δ` for `m ≥ 2`.
* `Papers.arxiv_2402_14249.eTilde`,
  `Papers.arxiv_2402_14249.isPhiCompatible_eTilde`,
  `Papers.arxiv_2402_14249.eTilde_unique`,
  `Papers.arxiv_2402_14249.basisRestrictedTwoCocycle`,
  `Papers.arxiv_2402_14249.H2BasisPair`,
  `Papers.arxiv_2402_14249.mem_H2BasisPair_iff_paper_families`,
  `Papers.arxiv_2402_14249.card_H2BasisPair`,
  `Papers.arxiv_2402_14249.heisenbergH2Basis`,
  `Papers.arxiv_2402_14249.H2StarBasisIdx`,
  `Papers.arxiv_2402_14249.card_H2StarBasisIdx`,
  `Papers.arxiv_2402_14249.maintheorem_basis`,
  `Papers.arxiv_2402_14249.maintheorem_finrank`:
  canonical compatible maps, explicit basis of `H^2(h_m^λ)`, and the main theorem for `m ≥ 2`.
* `Papers.arxiv_2402_14249.erratum5_connectingDelta_eq_zero_h1_zero_zmod3`,
  `Papers.arxiv_2402_14249.erratum5_finrank_h1_zero_zmod3`,
  `Papers.arxiv_2402_14249.erratum5_finrank_h1_zero_zmod3_ne`:
  dimension counterexample at `m = 1` over `ZMod 3`.
-/

public section

namespace Papers.arxiv_2402_14249

open LieAlgebra.RestrictedCohomology LieAlgebra.SymplecticHeisenbergLie

/-! ### Part 2: Derived Subalgebra, `[p]`-Span, `H^1_* = H^1`, and Decoupled Exact Sequence -/

section FirstCohomologyAndDecoupling

private lemma ofHeisenberg_eq_sum_add_center {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (x : RestrictedHeisenberg p F m lam) :
    x = (∑ i : Fin (2 * m),
        coordEquiv F m x.toHeisenberg ⟨i.1, by omega⟩ •
          ofHeisenberg (p := p) (lam := lam) (eBasis F m ⟨i.1, by omega⟩)) +
      x.toHeisenberg.centerCoord • ofHeisenberg (eCenter F m) := by
  apply RestrictedHeisenberg.ext
  have hx := heisenberg_eq_vecPart_add_centerCoord x.toHeisenberg
  have hsum :
      (∑ i : Fin (2 * m),
        coordEquiv F m x.toHeisenberg ⟨i.1, by omega⟩ •
          ofHeisenberg (p := p) (lam := lam) (eBasis F m ⟨i.1, by omega⟩)).toHeisenberg =
      ∑ i : Fin (2 * m),
        coordEquiv F m x.toHeisenberg ⟨i.1, by omega⟩ • eBasis F m ⟨i.1, by omega⟩ := by
    rw [← toHeisenbergEquiv_apply, map_sum]
    simp
  rw [toHeisenberg_add, hsum, toHeisenberg_smul, toHeisenberg_ofHeisenberg]
  simpa [vecPart_apply] using hx

/-- For `1 ≤ m`, the derived subalgebra of `RestrictedHeisenberg p F m lam` is spanned by the
central generator `e_{2m+1}`. -/
theorem derivedSeries_one_heisenberg (p : ℕ) (F : Type*) [CommRing F] {m : ℕ}
    (lam : Module.Dual F (Heisenberg F m)) (hm : 1 ≤ m) :
    (LieAlgebra.derivedSeries F (RestrictedHeisenberg p F m lam) 1).toSubmodule =
      Submodule.span F {ofHeisenberg (p := p) (lam := lam) (eCenter F m)} := by
  have hspan : (LieAlgebra.derivedSeries F (RestrictedHeisenberg p F m lam) 1).toSubmodule =
      Submodule.span F {z : RestrictedHeisenberg p F m lam |
        ∃ x y : RestrictedHeisenberg p F m lam, ⁅x, y⁆ = z} := by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
  apply le_antisymm
  · rw [hspan, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    have hbr : ⁅x, y⁆ =
        (∑ i : Fin m,
          (coordEquiv F m x.toHeisenberg ⟨i.1, by omega⟩ *
              coordEquiv F m y.toHeisenberg ⟨m + i.1, by omega⟩ -
            coordEquiv F m x.toHeisenberg ⟨m + i.1, by omega⟩ *
              coordEquiv F m y.toHeisenberg ⟨i.1, by omega⟩)) •
          ofHeisenberg (p := p) (lam := lam) (eCenter F m) := by
      apply RestrictedHeisenberg.ext
      simpa using bracket_eq_sum_eCenter x.toHeisenberg y.toHeisenberg
    rw [hbr]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    have hbr : ⁅ofHeisenberg (p := p) (lam := lam) (eBasis F m ⟨0, by omega⟩),
        ofHeisenberg (p := p) (lam := lam) (eBasis F m ⟨m + 0, by omega⟩)⁆ =
        ofHeisenberg (p := p) (lam := lam) (eCenter F m) := by
      apply RestrictedHeisenberg.ext
      simpa using bracket_eBasis_left_right (F := F) (m := m) ⟨0, by omega⟩
    rw [← hbr]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

/-- For `1 ≤ m`, the `[p]`-span of `RestrictedHeisenberg p F m lam` is contained in its derived
subalgebra. -/
theorem pSpan_le_derivedSeries_heisenberg (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F]
    [CharP F p] {m : ℕ} (lam : Module.Dual F (Heisenberg F m)) (hm : 1 ≤ m) :
    pSpan p F (RestrictedHeisenberg p F m lam) ≤
      (LieAlgebra.derivedSeries F (RestrictedHeisenberg p F m lam) 1).toSubmodule := by
  rw [derivedSeries_one_heisenberg p F lam hm, pSpan_def, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  rw [pMap_eq_ofHeisenberg_pMapCoeff, ofHeisenberg_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- For `1 ≤ m`, the inclusion `H^1_*(h_m^λ) ≃ₗ[F] H^1(h_m^λ)` is an isomorphism. -/
noncomputable def firstInclusionEquiv_heisenberg (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F]
    [CharP F p] {m : ℕ} (lam : Module.Dual F (Heisenberg F m)) (hm : 1 ≤ m) :
    RestrictedFirstCohomology p F (RestrictedHeisenberg p F m lam) ≃ₗ[F]
      ScalarFirstCohomology F (RestrictedHeisenberg p F m lam) :=
  firstInclusionEquiv p F (RestrictedHeisenberg p F m lam)
    (pSpan_le_derivedSeries_heisenberg p F lam hm)

private lemma heisenbergDual_mem_scalarFirstCohomology {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (i : Fin (2 * m)) :
    (toDual F (RestrictedHeisenberg p F m lam)).symm
        (heisenbergDual p F m lam ⟨i.1, by omega⟩) ∈
      ScalarFirstCohomology F (RestrictedHeisenberg p F m lam) := by
  rw [mem_scalarFirstCohomology_iff]
  intro x y
  rw [LinearEquiv.apply_symm_apply, heisenbergDual_apply, toHeisenberg_bracket,
    bracket_eq_sum_eCenter, map_smul, Pi.smul_apply, smul_eq_mul, coordEquiv_apply_lt, eCenter_vec]
  simp

private noncomputable def scalarFirstCohomologyCoordEquiv (p : ℕ) (F : Type*) [CommRing F] {m : ℕ}
    (lam : Module.Dual F (Heisenberg F m)) (hm : 1 ≤ m) :
    ScalarFirstCohomology F (RestrictedHeisenberg p F m lam) ≃ₗ[F] (Fin (2 * m) → F) where
  toFun ψ i :=
    toDual F (RestrictedHeisenberg p F m lam) ψ.1
      (ofHeisenberg (eBasis F m ⟨i.1, by omega⟩))
  invFun a :=
    ⟨∑ i : Fin (2 * m),
        a i • (toDual F (RestrictedHeisenberg p F m lam)).symm
          (heisenbergDual p F m lam ⟨i.1, by omega⟩),
      Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (heisenbergDual_mem_scalarFirstCohomology i)⟩
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv ψ := by
    apply Subtype.ext
    apply (toDual F (RestrictedHeisenberg p F m lam)).injective
    ext x
    have hc : toDual F (RestrictedHeisenberg p F m lam) ψ.1 (ofHeisenberg (eCenter F m)) = 0 := by
      have hbr : ofHeisenberg (p := p) (lam := lam) (eCenter F m) =
          ⁅ofHeisenberg (p := p) (lam := lam) (eBasis F m ⟨0, by omega⟩),
            ofHeisenberg (p := p) (lam := lam) (eBasis F m ⟨m + 0, by omega⟩)⁆ := by
        apply RestrictedHeisenberg.ext
        simpa using (bracket_eBasis_left_right (F := F) (m := m) ⟨0, by omega⟩).symm
      rw [hbr]
      exact (mem_scalarFirstCohomology_iff F _ ψ.1).mp ψ.2 _ _
    conv_rhs => rw [ofHeisenberg_eq_sum_add_center x]
    simp only [map_sum, map_smul, map_add, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearEquiv.apply_symm_apply, heisenbergDual_apply, smul_eq_mul, hc, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  right_inv a := by
    classical
    ext i
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearEquiv.apply_symm_apply, heisenbergDual_apply, toHeisenberg_ofHeisenberg,
      coordEquiv_eBasis, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : (⟨j.1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨i.1, by omega⟩ := fun h ↦
        hji (Fin.ext (by simpa using congrArg Fin.val h))
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Explicit basis `{e^1, ..., e^{2m}}` of `H^1(h_m^λ)` for `1 ≤ m`. -/
noncomputable def heisenbergH1Basis (p : ℕ) (F : Type*) [CommRing F] {m : ℕ}
    (lam : Module.Dual F (Heisenberg F m)) (hm : 1 ≤ m) :
    Module.Basis (Fin (2 * m)) F (ScalarFirstCohomology F (RestrictedHeisenberg p F m lam)) :=
  Module.Basis.ofEquivFun (scalarFirstCohomologyCoordEquiv p F lam hm)

@[simp]
theorem heisenbergH1Basis_apply {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (hm : 1 ≤ m) (i : Fin (2 * m)) :
    (heisenbergH1Basis p F lam hm i).1 =
      (toDual F (RestrictedHeisenberg p F m lam)).symm
        (heisenbergDual p F m lam ⟨i.1, by omega⟩) := by
  classical
  apply (toDual F (RestrictedHeisenberg p F m lam)).injective
  ext x
  have h1 : (heisenbergH1Basis p F lam hm i).1 =
      ∑ j : Fin (2 * m), (Pi.single i (1 : F) : Fin (2 * m) → F) j •
        (toDual F (RestrictedHeisenberg p F m lam)).symm
          (heisenbergDual p F m lam ⟨j.1, by omega⟩) := by
    simp [heisenbergH1Basis, scalarFirstCohomologyCoordEquiv]
  rw [h1]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearEquiv.apply_symm_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Explicit basis `{e^1, ..., e^{2m}}` of `H^1_*(h_m^λ)` for `1 ≤ m`. -/
noncomputable def heisenbergH1StarBasis (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p]
    {m : ℕ} (lam : Module.Dual F (Heisenberg F m)) (hm : 1 ≤ m) :
    Module.Basis (Fin (2 * m)) F
      (RestrictedFirstCohomology p F (RestrictedHeisenberg p F m lam)) :=
  (heisenbergH1Basis p F lam hm).map (firstInclusionEquiv_heisenberg p F lam hm).symm

@[simp]
theorem heisenbergH1StarBasis_apply {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F] [CharP F p]
    {m : ℕ} {lam : Module.Dual F (Heisenberg F m)} (hm : 1 ≤ m) (i : Fin (2 * m)) :
    (heisenbergH1StarBasis p F lam hm i).1 =
      (toDual F (RestrictedHeisenberg p F m lam)).symm
        (heisenbergDual p F m lam ⟨i.1, by omega⟩) := by
  have h := congrArg Subtype.val
    ((firstInclusionEquiv_heisenberg p F lam hm).apply_symm_apply
      (heisenbergH1Basis p F lam hm i))
  have hinc : (firstInclusionEquiv_heisenberg p F lam hm
      ((firstInclusionEquiv_heisenberg p F lam hm).symm (heisenbergH1Basis p F lam hm i))).1 =
      ((firstInclusionEquiv_heisenberg p F lam hm).symm (heisenbergH1Basis p F lam hm i)).1 := by
    rw [firstInclusionEquiv_heisenberg, firstInclusionEquiv_apply, firstInclusion_apply]
  rw [heisenbergH1StarBasis, Module.Basis.map_apply, ← hinc, h, heisenbergH1Basis_apply]

/-- Over any field `F` of prime characteristic `p` and `1 ≤ m`, `dim H^1_*(h_m^λ) = 2 * m`. -/
theorem finrank_restrictedFirstCohomology_heisenberg (p : ℕ) (F : Type*) [Fact p.Prime] [Field F]
    [CharP F p] {m : ℕ} (lam : Module.Dual F (Heisenberg F m)) (hm : 1 ≤ m) :
    Module.finrank F (RestrictedFirstCohomology p F (RestrictedHeisenberg p F m lam)) = 2 * m := by
  rw [Module.finrank_eq_card_basis (heisenbergH1StarBasis p F lam hm), Fintype.card_fin]

/-- For `1 ≤ m`, the Hochschild six-term exact sequence for `RestrictedHeisenberg p F m lam`
decouples into an isomorphism `H^1_* ≃ H^1` and the exact sequence
`0 → Hom_Fr(h_m^λ, F) → H^2_*(h_m^λ) → H^2(h_m^λ) →^Δ Hom_Fr(h_m^λ, H^1(h_m^λ))`. -/
theorem decoupled_exact_heisenberg (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p]
    {m : ℕ} (lam : Module.Dual F (Heisenberg F m)) (hm : 1 ≤ m) :
    Function.Bijective (firstInclusion p F (RestrictedHeisenberg p F m lam)) ∧
      Function.Injective (frobeniusToSecond p F (RestrictedHeisenberg p F m lam)) ∧
      LinearMap.range (frobeniusToSecond p F (RestrictedHeisenberg p F m lam)) =
        LinearMap.ker (secondForget p F (RestrictedHeisenberg p F m lam)) ∧
      LinearMap.range (secondForget p F (RestrictedHeisenberg p F m lam)) =
        LinearMap.ker (connectingDelta p F (RestrictedHeisenberg p F m lam)) :=
  hochschild_decoupled_exact p F (RestrictedHeisenberg p F m lam)
    (pSpan_le_derivedSeries_heisenberg p F lam hm)

/-- Explicit basis `[(0, ē^i)]` (`1 ≤ i ≤ 2m + 1`) of the image of `Hom_Fr(h_m^λ, F)` in
`H^2_*(h_m^λ)` for `1 ≤ m`. -/
noncomputable def rangeFrobeniusToSecondBasis_heisenberg (p : ℕ) (F : Type*) [Fact p.Prime]
    [CommRing F] [CharP F p] {m : ℕ} (lam : Module.Dual F (Heisenberg F m)) (hm : 1 ≤ m) :
    Module.Basis (Fin (2 * m + 1)) F
      (LinearMap.range (frobeniusToSecond p F (RestrictedHeisenberg p F m lam))) :=
  (frobeniusDualBasis_heisenberg p F m lam).map
    (LinearEquiv.ofInjective (frobeniusToSecond p F (RestrictedHeisenberg p F m lam))
      (frobeniusToSecond_injective p F (RestrictedHeisenberg p F m lam)
        (pSpan_le_derivedSeries_heisenberg p F lam hm)))

@[simp]
theorem rangeFrobeniusToSecondBasis_heisenberg_apply {p : ℕ} {F : Type*} [Fact p.Prime]
    [CommRing F] [CharP F p] {m : ℕ} {lam : Module.Dual F (Heisenberg F m)} (hm : 1 ≤ m)
    (i : Fin (2 * m + 1)) :
    (rangeFrobeniusToSecondBasis_heisenberg p F lam hm i :
        RestrictedSecondCohomology p F (RestrictedHeisenberg p F m lam)) =
      frobeniusToSecond p F (RestrictedHeisenberg p F m lam)
        (frobeniusDualBasis_heisenberg p F m lam i) := by
  simp [rangeFrobeniusToSecondBasis_heisenberg]

/-- Over any field `F` of prime characteristic `p` and `1 ≤ m`, the image of `Hom_Fr(h_m^λ, F)` in
`H^2_*(h_m^λ)` has dimension `2 * m + 1`. -/
theorem finrank_range_frobeniusToSecond_heisenberg (p : ℕ) (F : Type*) [Fact p.Prime] [Field F]
    [CharP F p] {m : ℕ} (lam : Module.Dual F (Heisenberg F m)) (hm : 1 ≤ m) :
    Module.finrank F
        (LinearMap.range (frobeniusToSecond p F (RestrictedHeisenberg p F m lam))) = 2 * m + 1 := by
  rw [Module.finrank_eq_card_basis (rangeFrobeniusToSecondBasis_heisenberg p F lam hm),
    Fintype.card_fin]

end FirstCohomologyAndDecoupling

/-! ### Part 3: Explicit Connecting Homomorphism Formulas and Vanishing for `m ≥ 2` -/

section ConnectingDelta

private lemma eval₂_apply_eCenter_expand {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)}
    (φ : ScalarTwoCochain F (RestrictedHeisenberg p F m lam))
    (h : RestrictedHeisenberg p F m lam) :
    eval₂ φ h (ofHeisenberg (eCenter F m)) =
      ∑ i : Fin (2 * m),
        coordEquiv F m h.toHeisenberg ⟨i.1, by omega⟩ *
          eval₂ φ (ofHeisenberg (eBasis F m ⟨i.1, by omega⟩)) (ofHeisenberg (eCenter F m)) := by
  have hh : h = (∑ i : Fin (2 * m),
      coordEquiv F m h.toHeisenberg ⟨i.1, by omega⟩ •
        ofHeisenberg (p := p) (lam := lam) (eBasis F m ⟨i.1, by omega⟩)) +
      h.toHeisenberg.centerCoord • ofHeisenberg (eCenter F m) :=
    ofHeisenberg_eq_sum_add_center h
  have hsum : ∀ (s : Finset (Fin (2 * m)))
      (f : Fin (2 * m) → RestrictedHeisenberg p F m lam) (z : RestrictedHeisenberg p F m lam),
      eval₂ φ (∑ i ∈ s, f i) z = ∑ i ∈ s, eval₂ φ (f i) z := by
    classical
    intro s f z
    induction s using Finset.induction_on with
    | empty => simp [eval₂_zero_left]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, eval₂_add_left, ih]
  conv_lhs => rw [hh]
  rw [eval₂_add_left, eval₂_smul_left, eval₂_self, mul_zero, add_zero, hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval₂_smul_left]

private lemma iterRightBracket_eq_zero_of_two_le {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (h g : RestrictedHeisenberg p F m lam) :
    ∀ {k : ℕ}, 2 ≤ k → iterRightBracket h g k = 0
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by
    rw [iterRightBracket_succ, iterRightBracket_succ, iterRightBracket_zero, ← lie_skew,
      lie_lie_restricted_eq_zero, neg_zero]
  | k + 3, _ => by
    rw [iterRightBracket_succ, iterRightBracket_eq_zero_of_two_le h g (by omega), zero_lie]

/-- Explicit formula for the connecting homomorphism `Δ` on `RestrictedHeisenberg p F m lam` in odd
prime characteristic `p > 2`. -/
theorem connectingDelta_formula_of_two_lt {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F]
    [CharP F p] (hp : 2 < p) {m : ℕ} {lam : Module.Dual F (Heisenberg F m)}
    (c : ScalarTwoCocycle F (RestrictedHeisenberg p F m lam))
    (g h : RestrictedHeisenberg p F m lam) :
    toDual F (RestrictedHeisenberg p F m lam)
        (connectingDelta p F (RestrictedHeisenberg p F m lam)
          (LieModule.Cohomology.secondCohomologyMk F (RestrictedHeisenberg p F m lam)
            (TrivialLieModule F (RestrictedHeisenberg p F m lam) F) c) g).1 h =
      (∑ i : Fin (2 * m + 1), coordEquiv F m g.toHeisenberg i ^ p * lam (eBasis F m i)) *
        (∑ i : Fin (2 * m),
          coordEquiv F m h.toHeisenberg ⟨i.1, by omega⟩ *
            eval₂ c.1 (ofHeisenberg (eBasis F m ⟨i.1, by omega⟩))
              (ofHeisenberg (eCenter F m))) := by
  rw [connectingDelta_mk_apply, ind₂_def, pMap_eq_of_two_lt hp,
    iterRightBracket_eq_zero_of_two_le h g (by omega), eval₂_zero_left, sub_zero,
    eval₂_smul_right, eval₂_apply_eCenter_expand]

/-- Explicit formula for the connecting homomorphism `Δ` on `RestrictedHeisenberg 2 F m lam` in
characteristic `2`. -/
theorem connectingDelta_formula_char_two {F : Type*} [CommRing F] [CharP F 2] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)}
    (c : ScalarTwoCocycle F (RestrictedHeisenberg 2 F m lam))
    (g h : RestrictedHeisenberg 2 F m lam) :
    toDual F (RestrictedHeisenberg 2 F m lam)
        (connectingDelta 2 F (RestrictedHeisenberg 2 F m lam)
          (LieModule.Cohomology.secondCohomologyMk F (RestrictedHeisenberg 2 F m lam)
            (TrivialLieModule F (RestrictedHeisenberg 2 F m lam) F) c) g).1 h =
      ((∑ i : Fin (2 * m + 1), coordEquiv F m g.toHeisenberg i ^ 2 * lam (eBasis F m i)) +
          ∑ j : Fin m,
            coordEquiv F m g.toHeisenberg ⟨j.1, by omega⟩ *
              coordEquiv F m g.toHeisenberg ⟨m + j.1, by omega⟩) *
        (∑ i : Fin (2 * m),
          coordEquiv F m h.toHeisenberg ⟨i.1, by omega⟩ *
            eval₂ c.1 (ofHeisenberg (eBasis F m ⟨i.1, by omega⟩))
              (ofHeisenberg (eCenter F m))) -
        eval₂ c.1 ⁅h, g⁆ g := by
  rw [connectingDelta_mk_apply, ind₂_def, pMap_eq_of_eq_two, show 2 - 1 = 1 by decide,
    iterRightBracket_succ, iterRightBracket_zero, eval₂_smul_right, eval₂_apply_eCenter_expand]

/-- For `2 ≤ m`, every scalar `2`-cocycle on `RestrictedHeisenberg p F m lam` vanishes whenever one
argument is the central generator `e_{2m+1}`. -/
theorem twoCocycle_apply_eCenter_eq_zero {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (hm : 2 ≤ m)
    (c : ScalarTwoCocycle F (RestrictedHeisenberg p F m lam))
    (x : RestrictedHeisenberg p F m lam) :
    eval₂ c.1 x (ofHeisenberg (eCenter F m)) = 0 := by
  let c' := LieModule.Cohomology.twoCocycleMap (trivialModEquiv p F m lam).toLinearMap
    (toHeisenbergEquiv p F m lam).symm.toLieHom c
  have h0 := lieTwoCocycle_apply_centralGen_eq_zero F m hm c' x.toHeisenberg
  have h1 := congrArg (TrivialLieModule.equiv F (Heisenberg F m) F) h0
  rw [map_zero] at h1
  have hgen : centralGen F m = eCenter F m := by
    ext <;> simp
  rw [hgen] at h1
  simpa [c', eval₂_def] using h1

/-- For `2 ≤ m`, the connecting homomorphism `Δ` on `RestrictedHeisenberg p F m lam` vanishes
identically. -/
theorem connectingDelta_eq_zero_heisenberg (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F]
    [CharP F p] {m : ℕ} (lam : Module.Dual F (Heisenberg F m)) (hm : 2 ≤ m) :
    connectingDelta p F (RestrictedHeisenberg p F m lam) = 0 := by
  apply LieModule.Cohomology.secondCohomology_hom_ext
  intro c
  apply LinearMap.ext
  intro g
  apply Subtype.ext
  apply (toDual F (RestrictedHeisenberg p F m lam)).injective
  ext h
  rw [connectingDelta_mk_apply, ind₂_def, LinearMap.zero_apply, LinearMap.zero_apply,
    ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
  have h1 : eval₂ c.1 h (LieAlgebra.pMap p F g) = 0 := by
    rw [pMap_eq_ofHeisenberg_pMapCoeff, ofHeisenberg_smul, eval₂_smul_right,
      twoCocycle_apply_eCenter_eq_zero hm c h, mul_zero]
  have h2 : eval₂ c.1 (iterRightBracket h g (p - 1)) g = 0 := by
    have hp1 : 1 ≤ p - 1 := by
      have := (Fact.out : p.Prime).two_le
      omega
    obtain ⟨k, hk⟩ : ∃ k, p - 1 = k + 1 := ⟨p - 2, by omega⟩
    rw [hk, iterRightBracket_succ]
    have hbr : ⁅iterRightBracket h g k, g⁆ =
        (∑ i : Fin m,
          (coordEquiv F m (iterRightBracket h g k).toHeisenberg ⟨i.1, by omega⟩ *
              coordEquiv F m g.toHeisenberg ⟨m + i.1, by omega⟩ -
            coordEquiv F m (iterRightBracket h g k).toHeisenberg ⟨m + i.1, by omega⟩ *
              coordEquiv F m g.toHeisenberg ⟨i.1, by omega⟩)) •
          ofHeisenberg (p := p) (lam := lam) (eCenter F m) := by
      apply RestrictedHeisenberg.ext
      simpa using bracket_eq_sum_eCenter (iterRightBracket h g k).toHeisenberg g.toHeisenberg
    rw [hbr, eval₂_smul_left, eval₂_skew, twoCocycle_apply_eCenter_eq_zero hm c g, neg_zero,
      mul_zero]
  rw [h1, h2, sub_self]

/-- For `2 ≤ m`, the sequence `0 → Hom_Fr(h_m^λ, F) → H^2_*(h_m^λ) → H^2(h_m^λ) → 0` is short
exact. -/
theorem short_exact_heisenberg (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p] {m : ℕ}
    (lam : Module.Dual F (Heisenberg F m)) (hm : 2 ≤ m) :
    Function.Injective (frobeniusToSecond p F (RestrictedHeisenberg p F m lam)) ∧
      LinearMap.range (frobeniusToSecond p F (RestrictedHeisenberg p F m lam)) =
        LinearMap.ker (secondForget p F (RestrictedHeisenberg p F m lam)) ∧
      Function.Surjective (secondForget p F (RestrictedHeisenberg p F m lam)) :=
  hochschild_short_exact_of_delta_zero p F (RestrictedHeisenberg p F m lam)
    (pSpan_le_derivedSeries_heisenberg p F lam (by omega))
    (connectingDelta_eq_zero_heisenberg p F lam hm)

end ConnectingDelta

/-! ### Part 4: Canonical Compatible Maps, `H^2` Basis, and Main Theorem -/

section MainTheorem

/-- Canonical `e^{s,t}`-compatible map `\widetilde{e^{s,t}}` on `RestrictedHeisenberg p F m lam`,
equal to `0` for `p > 2` and to `g ↦ g_s * g_t` for `p = 2`. -/
def eTilde (p : ℕ) (F : Type*) [CommRing F] (m : ℕ) (lam : Module.Dual F (Heisenberg F m))
    (s t : Fin (2 * m)) (g : RestrictedHeisenberg p F m lam) : F :=
  if p = 2 then
    coordEquiv F m g.toHeisenberg ⟨s.1, by omega⟩ *
      coordEquiv F m g.toHeisenberg ⟨t.1, by omega⟩
  else 0

/-- Definitional expansion of `eTilde`. -/
theorem eTilde_def (p : ℕ) (F : Type*) [CommRing F] (m : ℕ)
    (lam : Module.Dual F (Heisenberg F m)) (s t : Fin (2 * m))
    (g : RestrictedHeisenberg p F m lam) :
    eTilde p F m lam s t g =
      if p = 2 then
        coordEquiv F m g.toHeisenberg ⟨s.1, by omega⟩ *
          coordEquiv F m g.toHeisenberg ⟨t.1, by omega⟩
      else 0 := (rfl)

/-- For `2 < p`, `eTilde p F m lam s t` vanishes identically. -/
theorem eTilde_of_two_lt {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (hp : 2 < p) (s t : Fin (2 * m))
    (g : RestrictedHeisenberg p F m lam) :
    eTilde p F m lam s t g = 0 := by
  have hpne : p ≠ 2 := by omega
  rw [eTilde_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hpne

/-- In characteristic `2`, `eTilde 2 F m lam s t g = g_s * g_t`. -/
@[simp]
theorem eTilde_char_two {F : Type*} [CommRing F] {m : ℕ} {lam : Module.Dual F (Heisenberg F m)}
    (s t : Fin (2 * m)) (g : RestrictedHeisenberg 2 F m lam) :
    eTilde 2 F m lam s t g =
      coordEquiv F m g.toHeisenberg ⟨s.1, by omega⟩ *
        coordEquiv F m g.toHeisenberg ⟨t.1, by omega⟩ := by
  rw [eTilde_def]
  simp

/-- For `s ≠ t`, `eTilde p F m lam s t` vanishes on every canonical basis vector `e_k`. -/
@[simp]
theorem eTilde_eBasis_eq_zero {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} {s t : Fin (2 * m)} (hst : s ≠ t)
    (k : Fin (2 * m + 1)) :
    eTilde p F m lam s t (ofHeisenberg (eBasis F m k)) = 0 := by
  classical
  rw [eTilde_def, toHeisenberg_ofHeisenberg, coordEquiv_eBasis]
  split_ifs
  · simp only [Pi.single_apply]
    split_ifs with h1 h2
    · exfalso
      apply hst
      apply Fin.ext
      have hs := congrArg Fin.val h1
      have ht := congrArg Fin.val h2
      dsimp at hs ht
      omega
    · simp
    · simp
    · simp
  · rfl

private lemma eval₂_heisenbergBasisTwoCochain_eCenter_left {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (s t : Fin (2 * m))
    (y : RestrictedHeisenberg p F m lam) :
    eval₂ (heisenbergBasisTwoCochain p F m lam ⟨s.1, by omega⟩ ⟨t.1, by omega⟩)
      (ofHeisenberg (eCenter F m)) y = 0 := by
  rw [eval₂_heisenbergBasisTwoCochain, toHeisenberg_ofHeisenberg,
    coordEquiv_apply_lt (eCenter F m) s, coordEquiv_apply_lt (eCenter F m) t, eCenter_vec]
  simp

private lemma eval₂_heisenbergBasisTwoCochain_bracket_left {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (s t : Fin (2 * m))
    (x y z : RestrictedHeisenberg p F m lam) :
    eval₂ (heisenbergBasisTwoCochain p F m lam ⟨s.1, by omega⟩ ⟨t.1, by omega⟩) ⁅x, y⁆ z = 0 := by
  have hbr : ⁅x, y⁆ =
      (∑ i : Fin m,
        (coordEquiv F m x.toHeisenberg ⟨i.1, by omega⟩ *
            coordEquiv F m y.toHeisenberg ⟨m + i.1, by omega⟩ -
          coordEquiv F m x.toHeisenberg ⟨m + i.1, by omega⟩ *
            coordEquiv F m y.toHeisenberg ⟨i.1, by omega⟩)) •
        ofHeisenberg (p := p) (lam := lam) (eCenter F m) := by
    apply RestrictedHeisenberg.ext
    simpa using bracket_eq_sum_eCenter x.toHeisenberg y.toHeisenberg
  rw [hbr, eval₂_smul_left, eval₂_heisenbergBasisTwoCochain_eCenter_left, mul_zero]

/-- Every non-central basis `2`-cochain `e^{s,t}` (`s, t < 2m`) is an ordinary `2`-cocycle on
`RestrictedHeisenberg p F m lam`. -/
theorem heisenbergBasisTwoCochain_mem_twoCocycle (p : ℕ) (F : Type*) [CommRing F] (m : ℕ)
    (lam : Module.Dual F (Heisenberg F m)) (s t : Fin (2 * m)) :
    heisenbergBasisTwoCochain p F m lam ⟨s.1, by omega⟩ ⟨t.1, by omega⟩ ∈
      ScalarTwoCocycle F (RestrictedHeisenberg p F m lam) := by
  rw [mem_scalarTwoCocycle_iff_d₂Pos_eq_zero]
  ext v
  have hv : v = ![v 0, v 1, v 2] := funext fun k ↦ by fin_cases k <;> rfl
  rw [hv, d₂Pos_apply, zero_apply, eval₂_heisenbergBasisTwoCochain_bracket_left,
    eval₂_heisenbergBasisTwoCochain_bracket_left, eval₂_heisenbergBasisTwoCochain_bracket_left,
    sub_self, add_zero]

/-- For every prime `p` and `s, t : Fin (2 * m)`, `eTilde p F m lam s t` is `e^{s,t}`-compatible. -/
theorem isPhiCompatible_eTilde (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p]
    (m : ℕ) (lam : Module.Dual F (Heisenberg F m)) (s t : Fin (2 * m)) :
    IsPhiCompatible p F
      (heisenbergBasisTwoCochain p F m lam ⟨s.1, by omega⟩ ⟨t.1, by omega⟩)
      (eTilde p F m lam s t) := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · rw [isPhiCompatible_iff]
    refine ⟨fun a g ↦ ?_, fun g h ↦ ?_⟩
    · simp only [eTilde_char_two, toHeisenberg_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [eTilde_char_two, phiCompatSum_two, eval₂_heisenbergBasisTwoCochain,
        toHeisenberg_add, map_add, Pi.add_apply]
      rw [CharTwo.sub_eq_add]
      ring
  · have hp : 2 < p := by
      have h2 := (Fact.out : p.Prime).two_le
      have hne : p ≠ 2 := fun h ↦ by subst h; exact absurd hodd (by decide)
      omega
    rw [isPhiCompatible_iff]
    refine ⟨fun a g ↦ ?_, fun g h ↦ ?_⟩
    · rw [eTilde_of_two_lt hp, eTilde_of_two_lt hp, mul_zero]
    · rw [eTilde_of_two_lt hp, eTilde_of_two_lt hp, eTilde_of_two_lt hp,
        phiCompatSum_eq_zero_of_eval₂_lie_eq_zero p F (by omega) _
          (eval₂_heisenbergBasisTwoCochain_bracket_left s t),
        add_zero, add_zero]

/-- Uniqueness of `\widetilde{e^{s,t}}`: for `s ≠ t`, any `e^{s,t}`-compatible map vanishing on
every basis vector `e_k` equals `eTilde p F m lam s t`. -/
theorem eTilde_unique {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F] [CharP F p] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} {s t : Fin (2 * m)} (hst : s ≠ t)
    {ω : RestrictedHeisenberg p F m lam → F}
    (hω : IsPhiCompatible p F
      (heisenbergBasisTwoCochain p F m lam ⟨s.1, by omega⟩ ⟨t.1, by omega⟩) ω)
    (hvan : ∀ k : Fin (2 * m + 1), ω (ofHeisenberg (eBasis F m k)) = 0) :
    ω = eTilde p F m lam s t := by
  let c : ScalarTwoCocycle F (RestrictedHeisenberg p F m lam) :=
    ⟨heisenbergBasisTwoCochain p F m lam ⟨s.1, by omega⟩ ⟨t.1, by omega⟩,
      heisenbergBasisTwoCochain_mem_twoCocycle p F m lam s t⟩
  have h1 : ω = tildeMap p F (restrictedBasis p F m lam) c :=
    tildeMap_unique p F (restrictedBasis p F m lam) c hω fun k ↦ by
      rw [restrictedBasis_apply]
      exact hvan k
  have h2 : eTilde p F m lam s t = tildeMap p F (restrictedBasis p F m lam) c :=
    tildeMap_unique p F (restrictedBasis p F m lam) c
      (isPhiCompatible_eTilde p F m lam s t) fun k ↦ by
        rw [restrictedBasis_apply]
        exact eTilde_eBasis_eq_zero hst k
  exact h1.trans h2.symm

/-- The canonical restricted `2`-cocycle `(e^{s,t}, \widetilde{e^{s,t}})` on
`RestrictedHeisenberg p F m lam` for `s, t : Fin (2 * m)`. -/
def basisRestrictedTwoCocycle (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p]
    (m : ℕ) (lam : Module.Dual F (Heisenberg F m)) (s t : Fin (2 * m)) :
    RestrictedTwoCocycle p F (RestrictedHeisenberg p F m lam) :=
  ⟨⟨heisenbergBasisTwoCochain p F m lam ⟨s.1, by omega⟩ ⟨t.1, by omega⟩,
      eTilde p F m lam s t,
      isPhiCompatible_eTilde p F m lam s t⟩,
    (mem_restrictedTwoCocycle_iff p F (RestrictedHeisenberg p F m lam) _).mpr
      ⟨(mem_scalarTwoCocycle_iff_d₂Pos_eq_zero F (RestrictedHeisenberg p F m lam) _).mp
          (heisenbergBasisTwoCochain_mem_twoCocycle p F m lam s t),
       by
         funext h g
         rw [ind₂_def, pMap_eq_ofHeisenberg_pMapCoeff, ofHeisenberg_smul, eval₂_smul_right,
           eval₂_skew, eval₂_heisenbergBasisTwoCochain_eCenter_left, neg_zero, mul_zero, zero_sub]
         have hp1 : 1 ≤ p - 1 := by
           have := (Fact.out : p.Prime).two_le
           omega
         obtain ⟨k, hk⟩ : ∃ k, p - 1 = k + 1 := ⟨p - 2, by omega⟩
         rw [hk, iterRightBracket_succ, eval₂_heisenbergBasisTwoCochain_bracket_left, neg_zero]
         rfl⟩⟩

@[simp]
theorem basisRestrictedTwoCocycle_cochain {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F]
    [CharP F p] {m : ℕ} {lam : Module.Dual F (Heisenberg F m)} (s t : Fin (2 * m)) :
    (basisRestrictedTwoCocycle p F m lam s t).1.cochain =
      heisenbergBasisTwoCochain p F m lam ⟨s.1, by omega⟩ ⟨t.1, by omega⟩ := (rfl)

@[simp]
theorem basisRestrictedTwoCocycle_map {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F]
    [CharP F p] {m : ℕ} {lam : Module.Dual F (Heisenberg F m)} (s t : Fin (2 * m)) :
    (basisRestrictedTwoCocycle p F m lam s t).1.map = eTilde p F m lam s t := (rfl)

/-- Index set of ordered pairs `(s, t)` with `s < t` and `(s, t) ≠ (m - 1, 2m - 1)`, indexing the
standard basis of `H^2(h_m^λ)` for `m ≥ 2`. -/
abbrev H2BasisPair (m : ℕ) :=
  { q : Fin (2 * m) × Fin (2 * m) // q.1 < q.2 ∧ ¬(q.1.1 = m - 1 ∧ q.2.1 = 2 * m - 1) }

/-- Characterization of `H2BasisPair m` as the exact union of the five explicit index families. -/
theorem mem_H2BasisPair_iff_paper_families {m : ℕ} (q : Fin (2 * m) × Fin (2 * m)) :
    (q.1 < q.2 ∧ ¬(q.1.1 = m - 1 ∧ q.2.1 = 2 * m - 1)) ↔
      (∃ i j : Fin m, i < j ∧ q = (⟨i.1, by omega⟩, ⟨j.1, by omega⟩)) ∨
      (∃ i j : Fin m, i < j ∧ q = (⟨m + i.1, by omega⟩, ⟨m + j.1, by omega⟩)) ∨
      (∃ i j : Fin m, i < j ∧ q = (⟨i.1, by omega⟩, ⟨m + j.1, by omega⟩)) ∨
      (∃ i j : Fin m, i < j ∧ q = (⟨j.1, by omega⟩, ⟨m + i.1, by omega⟩)) ∨
      (∃ i : Fin m, i.1 + 1 < m ∧ q = (⟨i.1, by omega⟩, ⟨m + i.1, by omega⟩)) := by
  rcases q with ⟨s, t⟩
  constructor
  · rintro ⟨hst, hne⟩
    dsimp only at hst hne
    have hst' : s.1 < t.1 := hst
    by_cases hs : s.1 < m
    · by_cases ht : t.1 < m
      · exact Or.inl ⟨⟨s.1, hs⟩, ⟨t.1, ht⟩, hst', Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      · have htm : t.1 - m < m := by omega
        by_cases hcmp : s.1 < t.1 - m
        · exact Or.inr <| Or.inr <| Or.inl
            ⟨⟨s.1, hs⟩, ⟨t.1 - m, htm⟩, hcmp,
              Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))⟩
        · by_cases hcmp' : t.1 - m < s.1
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inl
              ⟨⟨t.1 - m, htm⟩, ⟨s.1, hs⟩, hcmp',
                Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))⟩
          · have heq : s.1 = t.1 - m := by omega
            have hlt : s.1 + 1 < m := by
              by_contra hge
              have htlt : t.1 < 2 * m := t.2
              exact hne ⟨by omega, by omega⟩
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr
              ⟨⟨s.1, hs⟩, hlt, Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))⟩
    · exact Or.inr <| Or.inl
        ⟨⟨s.1 - m, by omega⟩, ⟨t.1 - m, by omega⟩, by change s.1 - m < t.1 - m; omega,
          Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
  · rintro (⟨i, j, hij, hq⟩ | ⟨i, j, hij, hq⟩ | ⟨i, j, hij, hq⟩ | ⟨i, j, hij, hq⟩ | ⟨i, hi, hq⟩)
    · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
      have hij' : i.1 < j.1 := hij
      exact ⟨hij', fun h ↦ by dsimp at h; omega⟩
    · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
      have hij' : i.1 < j.1 := hij
      exact ⟨by change m + i.1 < m + j.1; omega, fun h ↦ by dsimp at h; omega⟩
    · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
      have hij' : i.1 < j.1 := hij
      exact ⟨by change i.1 < m + j.1; omega, fun h ↦ by dsimp at h; omega⟩
    · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
      have hij' : i.1 < j.1 := hij
      exact ⟨by change j.1 < m + i.1; omega, fun h ↦ by dsimp at h; omega⟩
    · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
      exact ⟨by change i.1 < m + i.1; omega, fun h ↦ by dsimp at h; omega⟩

private lemma ofFinEmbEquiv_symm_pair {n : ℕ} {x y : Fin n} (hxy : x < y) :
    let s : Set.powersetCard (Fin n) 2 := ⟨{x, y}, Finset.card_pair hxy.ne⟩
    Set.powersetCard.ofFinEmbEquiv.symm s 0 = x ∧
      Set.powersetCard.ofFinEmbEquiv.symm s 1 = y := by
  intro s
  have hS : s.1.card = 2 := s.2
  have h1 := Finset.orderEmbOfFin_unique hS
    (f := Set.powersetCard.ofFinEmbEquiv.symm s)
    (fun j ↦ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨j, rfl⟩)
    (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono
  have h2 : ⇑(s.1.orderEmbOfFin hS) = ![x, y] := by
    symm
    refine Finset.orderEmbOfFin_unique hS (fun j ↦ ?_) (fun i j hij ↦ ?_)
    · fin_cases j <;> simp [s]
    · fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · exact hxy
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
  have hfun : ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) = ![x, y] := h1.trans h2
  exact ⟨by simpa using congrFun hfun 0, by simpa using congrFun hfun 1⟩

private lemma powersetCard_two_eq_pair {n : ℕ} (s : Set.powersetCard (Fin n) 2) :
    s.1 = {Set.powersetCard.ofFinEmbEquiv.symm s 0,
      Set.powersetCard.ofFinEmbEquiv.symm s 1} := by
  let f := Set.powersetCard.ofFinEmbEquiv.symm s
  have h01 : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 2) < 1)
  have hsub : {f 0, f 1} ⊆ s.1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨0, rfl⟩
    · rw [Finset.mem_singleton.mp hx]
      exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨1, rfl⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair h01.ne, s.2])).symm

private lemma paperVecEquiv_last_left {m : ℕ} (hm : 1 ≤ m) :
    paperVecEquiv m ⟨m - 1, by omega⟩ = ⟨2 * m - 2, by omega⟩ := by
  have h := paperVecEquiv_left m ⟨m - 1, by omega⟩
  convert h using 1
  exact Fin.ext (by dsimp; omega)

private lemma paperVecEquiv_last_right {m : ℕ} (hm : 1 ≤ m) :
    paperVecEquiv m ⟨2 * m - 1, by omega⟩ = ⟨2 * m - 1, by omega⟩ := by
  have h := paperVecEquiv_right m ⟨m - 1, by omega⟩
  have h1 : (⟨m + (m - 1), by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h2 : (⟨2 * (m - 1) + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2] at h
  exact h

private lemma pair_paperVecEquiv_eq_lastSympPair_iff {m : ℕ} (hm : 1 ≤ m)
    {a b : Fin (2 * m)} (hab : a < b) :
    ({paperVecEquiv m a, paperVecEquiv m b} : Finset (Fin (2 * m))) = (lastSympPair m hm).1 ↔
      a.1 = m - 1 ∧ b.1 = 2 * m - 1 := by
  have hlast : (lastSympPair m hm).1 =
      {paperVecEquiv m ⟨m - 1, by omega⟩, paperVecEquiv m ⟨2 * m - 1, by omega⟩} := by
    rw [lastSympPair_val, paperVecEquiv_last_left hm, paperVecEquiv_last_right hm]
  rw [hlast]
  constructor
  · intro heq
    have ha : paperVecEquiv m a ∈
        ({paperVecEquiv m ⟨m - 1, by omega⟩, paperVecEquiv m ⟨2 * m - 1, by omega⟩} :
          Finset (Fin (2 * m))) := heq ▸ Finset.mem_insert_self _ _
    have hb : paperVecEquiv m b ∈
        ({paperVecEquiv m ⟨m - 1, by omega⟩, paperVecEquiv m ⟨2 * m - 1, by omega⟩} :
          Finset (Fin (2 * m))) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, (paperVecEquiv m).injective.eq_iff,
      Fin.ext_iff] at ha hb
    have hab' : a.1 < b.1 := hab
    omega
  · rintro ⟨ha, hb⟩
    have ha' : a = ⟨m - 1, by omega⟩ := Fin.ext ha
    have hb' : b = ⟨2 * m - 1, by omega⟩ := Fin.ext hb
    rw [ha', hb']

private def h2BasisPairEquivPowerset (m : ℕ) (hm : 1 ≤ m) :
    H2BasisPair m ≃
      { s : Set.powersetCard (Fin (2 * m)) 2 // s ≠ lastSympPair m hm } where
  toFun q :=
    ⟨⟨{paperVecEquiv m q.1.1, paperVecEquiv m q.1.2},
        Finset.card_pair ((paperVecEquiv m).injective.ne q.2.1.ne)⟩,
      fun heq ↦ q.2.2 <| (pair_paperVecEquiv_eq_lastSympPair_iff hm q.2.1).mp
        (congrArg Subtype.val heq)⟩
  invFun s :=
    let x := (paperVecEquiv m).symm (Set.powersetCard.ofFinEmbEquiv.symm s.1 0)
    let y := (paperVecEquiv m).symm (Set.powersetCard.ofFinEmbEquiv.symm s.1 1)
    have hxy : x ≠ y := fun h ↦ by
      have h01 := (Set.powersetCard.ofFinEmbEquiv.symm s.1).strictMono (by decide : (0 : Fin 2) < 1)
      exact h01.ne ((paperVecEquiv m).symm.injective h)
    have hlt : min x y < max x y := by
      rcases lt_or_gt_of_ne hxy with h | h
      · simpa [min_eq_left h.le, max_eq_right h.le] using h
      · simpa [min_eq_right h.le, max_eq_left h.le] using h
    have hset : ({paperVecEquiv m (min x y), paperVecEquiv m (max x y)} :
        Finset (Fin (2 * m))) = s.1.1 := by
      rw [powersetCard_two_eq_pair s.1]
      rcases lt_or_gt_of_ne hxy with h | h
      · simp [min_eq_left h.le, max_eq_right h.le, x, y]
      · rw [min_eq_right h.le, max_eq_left h.le, Finset.pair_comm]
        simp [x, y]
    ⟨(min x y, max x y), hlt, fun hlast ↦ s.2 <| Subtype.ext <|
      hset.symm.trans ((pair_paperVecEquiv_eq_lastSympPair_iff hm hlt).mpr hlast)⟩
  left_inv q := by
    apply Subtype.ext
    rcases q with ⟨⟨a, b⟩, hab, hne⟩
    dsimp only
    let u : Set.powersetCard (Fin (2 * m)) 2 :=
      ⟨{paperVecEquiv m a, paperVecEquiv m b},
        Finset.card_pair ((paperVecEquiv m).injective.ne hab.ne)⟩
    have hpair : ({Set.powersetCard.ofFinEmbEquiv.symm u 0,
        Set.powersetCard.ofFinEmbEquiv.symm u 1} : Finset (Fin (2 * m))) =
        {paperVecEquiv m a, paperVecEquiv m b} := (powersetCard_two_eq_pair u).symm
    have h0 : (paperVecEquiv m).symm (Set.powersetCard.ofFinEmbEquiv.symm u 0) ∈
        ({a, b} : Finset (Fin (2 * m))) := by
      have hm0 : Set.powersetCard.ofFinEmbEquiv.symm u 0 ∈
          ({paperVecEquiv m a, paperVecEquiv m b} : Finset (Fin (2 * m))) :=
        hpair ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 ⊢
      rcases hm0 with h | h <;> simp [h]
    have h1 : (paperVecEquiv m).symm (Set.powersetCard.ofFinEmbEquiv.symm u 1) ∈
        ({a, b} : Finset (Fin (2 * m))) := by
      have hm1 : Set.powersetCard.ofFinEmbEquiv.symm u 1 ∈
          ({paperVecEquiv m a, paperVecEquiv m b} : Finset (Fin (2 * m))) :=
        hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 ⊢
      rcases hm1 with h | h <;> simp [h]
    have hne01 : (paperVecEquiv m).symm (Set.powersetCard.ofFinEmbEquiv.symm u 0) ≠
        (paperVecEquiv m).symm (Set.powersetCard.ofFinEmbEquiv.symm u 1) := fun h ↦ by
      have hlt := (Set.powersetCard.ofFinEmbEquiv.symm u).strictMono (by decide : (0 : Fin 2) < 1)
      exact hlt.ne ((paperVecEquiv m).symm.injective h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hne01
    · change (min _ _, max _ _) = (a, b)
      rw [h0, h1, min_eq_left hab.le, max_eq_right hab.le]
    · change (min _ _, max _ _) = (a, b)
      rw [h0, h1, min_eq_right hab.le, max_eq_left hab.le]
    · exact absurd (h0.trans h1.symm) hne01
  right_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only
    let x := (paperVecEquiv m).symm (Set.powersetCard.ofFinEmbEquiv.symm s.1 0)
    let y := (paperVecEquiv m).symm (Set.powersetCard.ofFinEmbEquiv.symm s.1 1)
    have hxy : x ≠ y := fun h ↦ by
      have h01 := (Set.powersetCard.ofFinEmbEquiv.symm s.1).strictMono (by decide : (0 : Fin 2) < 1)
      exact h01.ne ((paperVecEquiv m).symm.injective h)
    rw [powersetCard_two_eq_pair s.1]
    rcases lt_or_gt_of_ne hxy with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, x, y]
    · rw [min_eq_right h.le, max_eq_left h.le, Finset.pair_comm]
      simp [x, y]

/-- For `1 ≤ m`, the number of basis index pairs in `H2BasisPair m` is `2 * m ^ 2 - m - 1`. -/
theorem card_H2BasisPair (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (H2BasisPair m) = 2 * m ^ 2 - m - 1 := by
  by_cases hm2 : 2 ≤ m
  · rw [Fintype.card_congr (h2BasisPairEquivPowerset m hm),
      ← Module.finrank_eq_card_basis (secondCohomologyBasis (ZMod 2) m hm2),
      finrank_secondCohomology (F := ZMod 2) m hm2]
  · have hm1 : m = 1 := by omega
    subst hm1
    have hempty : IsEmpty (H2BasisPair 1) := ⟨fun ⟨⟨a, b⟩, hab, hne⟩ ↦ by
      have ha := a.2; have hb := b.2; have hab' : a.1 < b.1 := hab
      exact hne ⟨by omega, by omega⟩⟩
    simp

private def pairSign {F : Type*} [CommRing F] {m : ℕ} (q : H2BasisPair m) : Fˣ :=
  if paperVecEquiv m q.1.1 < paperVecEquiv m q.1.2 then 1 else -1

private lemma basisTwoCocycle_eval_vecIncl {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (a b k₀ k₁ : Fin (2 * m)) :
    eval₂ (heisenbergBasisTwoCochain p F m lam ⟨a.1, by omega⟩ ⟨b.1, by omega⟩)
        (ofHeisenberg (vecIncl F m (Pi.basisFun F (Fin (2 * m)) k₀)))
        (ofHeisenberg (vecIncl F m (Pi.basisFun F (Fin (2 * m)) k₁))) =
      (if paperVecEquiv m a = k₀ then (1 : F) else 0) *
          (if paperVecEquiv m b = k₁ then (1 : F) else 0) -
        (if paperVecEquiv m b = k₀ then (1 : F) else 0) *
          (if paperVecEquiv m a = k₁ then (1 : F) else 0) := by
  classical
  rw [eval₂_heisenbergBasisTwoCochain, toHeisenberg_ofHeisenberg, toHeisenberg_ofHeisenberg,
    coordEquiv_apply_lt, coordEquiv_apply_lt, coordEquiv_apply_lt, coordEquiv_apply_lt,
    vecIncl_apply, vecIncl_apply]
  simp only [Pi.basisFun_apply, Pi.single_apply]

private lemma basisTwoCocycle_repr_eq {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (hm : 2 ≤ m) (q : H2BasisPair m) :
    LieModule.Cohomology.secondCohomologyMk F (RestrictedHeisenberg p F m lam)
        (TrivialLieModule F (RestrictedHeisenberg p F m lam) F)
        ⟨heisenbergBasisTwoCochain p F m lam ⟨q.1.1.1, by omega⟩ ⟨q.1.2.1, by omega⟩,
          heisenbergBasisTwoCochain_mem_twoCocycle p F m lam q.1.1 q.1.2⟩ =
      (pairSign (F := F) q : F) •
        (((secondCohomologyBasis F m hm).map
            (scalarSecondCohomologyEquivHeisenberg p F m lam).symm).reindex
          (h2BasisPairEquivPowerset m (by omega)).symm q) := by
  classical
  let B₀ := (secondCohomologyBasis F m hm).map
    (scalarSecondCohomologyEquivHeisenberg p F m lam).symm
  let B₁ := B₀.reindex (h2BasisPairEquivPowerset m (by omega)).symm
  apply B₁.repr.injective
  ext r
  change B₁.repr _ r = B₁.repr ((pairSign (F := F) q : F) • B₁ q) r
  simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hrepr : ∀ x, B₁.repr x r =
      (secondCohomologyBasis F m hm).repr
        (scalarSecondCohomologyEquivHeisenberg p F m lam x)
        (h2BasisPairEquivPowerset m (by omega) r) := fun x ↦ by
    simp [B₁, B₀]
  rw [hrepr, scalarSecondCohomologyEquivHeisenberg_mk, secondCohomologyBasis_repr_mk]
  let c : ScalarTwoCocycle F (RestrictedHeisenberg p F m lam) :=
    ⟨heisenbergBasisTwoCochain p F m lam ⟨q.1.1.1, by omega⟩ ⟨q.1.2.1, by omega⟩,
      heisenbergBasisTwoCochain_mem_twoCocycle p F m lam q.1.1 q.1.2⟩
  have heval_pair : ∀ (t : Set.powersetCard (Fin (2 * m)) 2),
      TrivialLieModule.equiv F (Heisenberg F m) F
        ((LieModule.Cohomology.twoCocycleMap (trivialModEquiv p F m lam).toLinearMap
            (toHeisenbergEquiv p F m lam).symm.toLieHom c).1
          (vecIncl F m ((Pi.basisFun F (Fin (2 * m))).alternatingTuple t 0))
          (vecIncl F m ((Pi.basisFun F (Fin (2 * m))).alternatingTuple t 1))) =
      (if paperVecEquiv m q.1.1 = Set.powersetCard.ofFinEmbEquiv.symm t 0 then (1 : F) else 0) *
          (if paperVecEquiv m q.1.2 = Set.powersetCard.ofFinEmbEquiv.symm t 1 then (1 : F) else 0) -
        (if paperVecEquiv m q.1.2 = Set.powersetCard.ofFinEmbEquiv.symm t 0 then (1 : F) else 0) *
          (if paperVecEquiv m q.1.1 =
            Set.powersetCard.ofFinEmbEquiv.symm t 1 then (1 : F) else 0) :=
    fun t ↦ by
      rw [Module.Basis.alternatingTuple_apply, Module.Basis.alternatingTuple_apply]
      simpa [c, eval₂_def] using basisTwoCocycle_eval_vecIncl (p := p) (F := F) (m := m)
        (lam := lam) q.1.1 q.1.2
        (Set.powersetCard.ofFinEmbEquiv.symm t 0) (Set.powersetCard.ofFinEmbEquiv.symm t 1)
  rw [heval_pair, heval_pair]
  have hlast_zero :
      (if paperVecEquiv m q.1.1 =
          Set.powersetCard.ofFinEmbEquiv.symm (lastSympPair m (by omega)) 0 then (1 : F) else 0) *
        (if paperVecEquiv m q.1.2 =
          Set.powersetCard.ofFinEmbEquiv.symm (lastSympPair m (by omega)) 1 then (1 : F) else 0) -
      (if paperVecEquiv m q.1.2 =
          Set.powersetCard.ofFinEmbEquiv.symm (lastSympPair m (by omega)) 0 then (1 : F) else 0) *
        (if paperVecEquiv m q.1.1 =
          Set.powersetCard.ofFinEmbEquiv.symm (lastSympPair m (by omega)) 1 then (1 : F) else 0) =
      0 := by
    have hlt : (⟨2 * m - 2, by omega⟩ : Fin (2 * m)) < ⟨2 * m - 1, by omega⟩ := by
      change 2 * m - 2 < 2 * m - 1; omega
    obtain ⟨h0, h1⟩ := ofFinEmbEquiv_symm_pair hlt
    have hlast_eq : lastSympPair m (by omega) =
        ⟨{⟨2 * m - 2, by omega⟩, ⟨2 * m - 1, by omega⟩}, Finset.card_pair hlt.ne⟩ :=
      Subtype.ext (lastSympPair_val m (by omega))
    rw [hlast_eq, h0, h1]
    have hterm1 :
        (if paperVecEquiv m q.1.1 = ⟨2 * m - 2, by omega⟩ then (1 : F) else 0) *
          (if paperVecEquiv m q.1.2 = ⟨2 * m - 1, by omega⟩ then (1 : F) else 0) = 0 := by
      split_ifs with ha hb
      · exfalso
        apply q.2.2
        rw [← paperVecEquiv_last_left (by omega)] at ha
        rw [← paperVecEquiv_last_right (by omega)] at hb
        exact ⟨congrArg Fin.val ((paperVecEquiv m).injective ha),
          congrArg Fin.val ((paperVecEquiv m).injective hb)⟩
      · simp
      · simp
      · simp
    have hterm2 :
        (if paperVecEquiv m q.1.2 = ⟨2 * m - 2, by omega⟩ then (1 : F) else 0) *
          (if paperVecEquiv m q.1.1 = ⟨2 * m - 1, by omega⟩ then (1 : F) else 0) = 0 := by
      split_ifs with ha hb
      · exfalso
        rw [← paperVecEquiv_last_left (by omega)] at ha
        rw [← paperVecEquiv_last_right (by omega)] at hb
        have h1' := congrArg Fin.val ((paperVecEquiv m).injective ha)
        have h2' := congrArg Fin.val ((paperVecEquiv m).injective hb)
        have hq : q.1.1.1 < q.1.2.1 := q.2.1
        dsimp at h1' h2'
        omega
      · simp
      · simp
      · simp
    rw [hterm1, hterm2, sub_self]
  rw [hlast_zero, mul_zero, sub_zero]
  let sr := (h2BasisPairEquivPowerset m (by omega) r).1
  by_cases hqr : q = r
  · subst hqr
    simp only [↓reduceIte, pairSign]
    rcases lt_or_gt_of_ne ((paperVecEquiv m).injective.ne q.2.1.ne) with hlt | hgt
    · have hp := ofFinEmbEquiv_symm_pair hlt
      have hsr : sr = ⟨{paperVecEquiv m q.1.1, paperVecEquiv m q.1.2},
          Finset.card_pair hlt.ne⟩ := rfl
      have h0 : Set.powersetCard.ofFinEmbEquiv.symm sr 0 = paperVecEquiv m q.1.1 := by
        rw [hsr]; exact hp.1
      have h1 : Set.powersetCard.ofFinEmbEquiv.symm sr 1 = paperVecEquiv m q.1.2 := by
        rw [hsr]; exact hp.2
      rw [h0, h1]
      simp [hlt, hlt.ne, hlt.ne.symm]
    · have hp := ofFinEmbEquiv_symm_pair hgt
      have hsr : sr = ⟨{paperVecEquiv m q.1.2, paperVecEquiv m q.1.1},
          Finset.card_pair hgt.ne⟩ := Subtype.ext (Finset.pair_comm _ _)
      have h0 : Set.powersetCard.ofFinEmbEquiv.symm sr 0 = paperVecEquiv m q.1.2 := by
        rw [hsr]; exact hp.1
      have h1 : Set.powersetCard.ofFinEmbEquiv.symm sr 1 = paperVecEquiv m q.1.1 := by
        rw [hsr]; exact hp.2
      rw [h0, h1]
      have hnot : ¬ paperVecEquiv m q.1.1 < paperVecEquiv m q.1.2 := not_lt.mpr hgt.le
      simp [hnot, hgt.ne, hgt.ne.symm]
  · simp only [hqr, ↓reduceIte]
    have hneq : (h2BasisPairEquivPowerset m (by omega) q).1.1 ≠ sr.1 := fun heq ↦
      hqr ((h2BasisPairEquivPowerset m (by omega)).injective (Subtype.ext (Subtype.ext heq)))
    have hpair_sr : sr.1 = {Set.powersetCard.ofFinEmbEquiv.symm sr 0,
        Set.powersetCard.ofFinEmbEquiv.symm sr 1} := powersetCard_two_eq_pair sr
    have hterm1 :
        (if paperVecEquiv m q.1.1 = Set.powersetCard.ofFinEmbEquiv.symm sr 0 then (1 : F) else 0) *
          (if paperVecEquiv m q.1.2 =
            Set.powersetCard.ofFinEmbEquiv.symm sr 1 then (1 : F) else 0) =
        0 := by
      split_ifs with ha hb
      · exfalso; apply hneq
        change ({paperVecEquiv m q.1.1, paperVecEquiv m q.1.2} : Finset (Fin (2 * m))) = sr.1
        rw [ha, hb, ← hpair_sr]
      · simp
      · simp
      · simp
    have hterm2 :
        (if paperVecEquiv m q.1.2 = Set.powersetCard.ofFinEmbEquiv.symm sr 0 then (1 : F) else 0) *
          (if paperVecEquiv m q.1.1 =
            Set.powersetCard.ofFinEmbEquiv.symm sr 1 then (1 : F) else 0) =
        0 := by
      split_ifs with ha hb
      · exfalso; apply hneq
        change ({paperVecEquiv m q.1.1, paperVecEquiv m q.1.2} : Finset (Fin (2 * m))) = sr.1
        rw [ha, hb, Finset.pair_comm, ← hpair_sr]
      · simp
      · simp
      · simp
    rw [hterm1, hterm2, sub_self]

/-- Explicit basis `{[e^{s,t}]}` indexed by `H2BasisPair m` of `H^2(h_m^λ)` for `2 ≤ m`. -/
noncomputable def heisenbergH2Basis (p : ℕ) (F : Type*) [CommRing F] {m : ℕ}
    (lam : Module.Dual F (Heisenberg F m)) (hm : 2 ≤ m) :
    Module.Basis (H2BasisPair m) F (ScalarSecondCohomology F (RestrictedHeisenberg p F m lam)) :=
  (((secondCohomologyBasis F m hm).map
      (scalarSecondCohomologyEquivHeisenberg p F m lam).symm).reindex
    (h2BasisPairEquivPowerset m (by omega)).symm).unitsSMul (pairSign (F := F))

@[simp]
theorem heisenbergH2Basis_apply {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (hm : 2 ≤ m) (q : H2BasisPair m) :
    heisenbergH2Basis p F lam hm q =
      LieModule.Cohomology.secondCohomologyMk F (RestrictedHeisenberg p F m lam)
        (TrivialLieModule F (RestrictedHeisenberg p F m lam) F)
        ⟨heisenbergBasisTwoCochain p F m lam ⟨q.1.1.1, by omega⟩ ⟨q.1.2.1, by omega⟩,
          heisenbergBasisTwoCochain_mem_twoCocycle p F m lam q.1.1 q.1.2⟩ := by
  rw [heisenbergH2Basis, Module.Basis.unitsSMul_apply, Units.smul_def,
    ← basisTwoCocycle_repr_eq hm q]

/-- Explicit linear splitting section `H^2(h_m^λ) →ₗ[F] H^2_*(h_m^λ)` sending each basis class
`[e^{s,t}]` to `[(e^{s,t}, \widetilde{e^{s,t}})]`. -/
noncomputable def heisenbergH2Section (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p]
    {m : ℕ} (lam : Module.Dual F (Heisenberg F m)) (hm : 2 ≤ m) :
    ScalarSecondCohomology F (RestrictedHeisenberg p F m lam) →ₗ[F]
      RestrictedSecondCohomology p F (RestrictedHeisenberg p F m lam) :=
  (heisenbergH2Basis p F lam hm).constr F fun q ↦
    restrictedSecondCohomologyMk p F (RestrictedHeisenberg p F m lam)
      (basisRestrictedTwoCocycle p F m lam q.1.1 q.1.2)

theorem heisenbergH2Section_basis {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F] [CharP F p]
    {m : ℕ} {lam : Module.Dual F (Heisenberg F m)} (hm : 2 ≤ m) (q : H2BasisPair m) :
    heisenbergH2Section p F lam hm (heisenbergH2Basis p F lam hm q) =
      restrictedSecondCohomologyMk p F (RestrictedHeisenberg p F m lam)
        (basisRestrictedTwoCocycle p F m lam q.1.1 q.1.2) := by
  rw [heisenbergH2Section, Module.Basis.constr_basis]

/-- `heisenbergH2Section` is a right inverse of `secondForget`. -/
@[simp]
theorem secondForget_heisenbergH2Section {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F]
    [CharP F p] {m : ℕ} {lam : Module.Dual F (Heisenberg F m)} (hm : 2 ≤ m)
    (x : ScalarSecondCohomology F (RestrictedHeisenberg p F m lam)) :
    secondForget p F (RestrictedHeisenberg p F m lam) (heisenbergH2Section p F lam hm x) = x := by
  have hcomp : (secondForget p F (RestrictedHeisenberg p F m lam)).comp
      (heisenbergH2Section p F lam hm) = LinearMap.id := by
    apply (heisenbergH2Basis p F lam hm).ext
    intro q
    rw [LinearMap.comp_apply, LinearMap.id_apply, heisenbergH2Section_basis, secondForget_mk,
      heisenbergH2Basis_apply]
    congr 1
    apply Subtype.ext
    rw [RestrictedTwoCocycle.coe_toScalarTwoCocycle, basisRestrictedTwoCocycle_cochain]
  exact DFunLike.congr_fun hcomp x

/-- Direct-sum splitting `H^2_*(h_m^λ) ≃ₗ[F] H^2(h_m^λ) × Hom_Fr(h_m^λ, F)` induced by
`heisenbergH2Section` and `frobeniusToSecond` for `2 ≤ m`. -/
noncomputable def restrictedSecondCohomologyEquivProd (p : ℕ) (F : Type*) [Fact p.Prime]
    [CommRing F] [CharP F p] {m : ℕ} (lam : Module.Dual F (Heisenberg F m)) (hm : 2 ≤ m) :
    RestrictedSecondCohomology p F (RestrictedHeisenberg p F m lam) ≃ₗ[F]
      ScalarSecondCohomology F (RestrictedHeisenberg p F m lam) ×
        FrobeniusHom p F (RestrictedHeisenberg p F m lam) F :=
  let eFr := LinearEquiv.ofInjective
    (frobeniusToSecond p F (RestrictedHeisenberg p F m lam))
    (frobeniusToSecond_injective p F (RestrictedHeisenberg p F m lam)
      (pSpan_le_derivedSeries_heisenberg p F lam (by omega)))
  let diffMem : ∀ y : RestrictedSecondCohomology p F (RestrictedHeisenberg p F m lam),
      y - heisenbergH2Section p F lam hm
          (secondForget p F (RestrictedHeisenberg p F m lam) y) ∈
        LinearMap.range (frobeniusToSecond p F (RestrictedHeisenberg p F m lam)) := fun y ↦ by
    rw [range_frobeniusToSecond_eq_ker_secondForget, LinearMap.mem_ker, map_sub,
      secondForget_heisenbergH2Section, sub_self]
  { toFun y :=
      (secondForget p F (RestrictedHeisenberg p F m lam) y,
        eFr.symm ⟨y - heisenbergH2Section p F lam hm
          (secondForget p F (RestrictedHeisenberg p F m lam) y), diffMem y⟩)
    invFun xf :=
      heisenbergH2Section p F lam hm xf.1 +
        frobeniusToSecond p F (RestrictedHeisenberg p F m lam) xf.2
    map_add' y₁ y₂ := by
      refine Prod.ext (map_add _ _ _) ?_
      dsimp only [Prod.snd_add]
      rw [← map_add]
      congr 1
      apply Subtype.ext
      simp only [Submodule.coe_add, map_add]
      abel
    map_smul' a y := by
      refine Prod.ext (map_smul _ _ _) ?_
      dsimp only [Prod.smul_snd, RingHom.id_apply]
      rw [← map_smul]
      congr 1
      apply Subtype.ext
      simp only [SetLike.val_smul, map_smul, smul_sub]
    left_inv y := by
      dsimp only
      have h : frobeniusToSecond p F (RestrictedHeisenberg p F m lam)
          (eFr.symm ⟨y - heisenbergH2Section p F lam hm
            (secondForget p F (RestrictedHeisenberg p F m lam) y), diffMem y⟩) =
          y - heisenbergH2Section p F lam hm
            (secondForget p F (RestrictedHeisenberg p F m lam) y) :=
        congrArg Subtype.val (eFr.apply_symm_apply ⟨_, diffMem y⟩)
      rw [h, add_sub_cancel]
    right_inv xf := by
      rcases xf with ⟨x, f⟩
      dsimp only
      have hfst : secondForget p F (RestrictedHeisenberg p F m lam)
          (heisenbergH2Section p F lam hm x +
            frobeniusToSecond p F (RestrictedHeisenberg p F m lam) f) = x := by
        have hfr : secondForget p F (RestrictedHeisenberg p F m lam)
            (frobeniusToSecond p F (RestrictedHeisenberg p F m lam) f) = 0 := by
          have hmem : frobeniusToSecond p F (RestrictedHeisenberg p F m lam) f ∈
              LinearMap.ker (secondForget p F (RestrictedHeisenberg p F m lam)) := by
            rw [← range_frobeniusToSecond_eq_ker_secondForget]
            exact ⟨f, rfl⟩
          exact LinearMap.mem_ker.mp hmem
        rw [map_add, secondForget_heisenbergH2Section, hfr, add_zero]
      refine Prod.ext hfst ?_
      dsimp only
      apply eFr.injective
      apply Subtype.ext
      let y := heisenbergH2Section p F lam hm x +
        frobeniusToSecond p F (RestrictedHeisenberg p F m lam) f
      have hdiff : y - heisenbergH2Section p F lam hm
          (secondForget p F (RestrictedHeisenberg p F m lam) y) =
          frobeniusToSecond p F (RestrictedHeisenberg p F m lam) f := by
        dsimp only [y]
        rw [hfst, add_sub_cancel_left]
      have happ : frobeniusToSecond p F (RestrictedHeisenberg p F m lam)
          (eFr.symm ⟨y - heisenbergH2Section p F lam hm
            (secondForget p F (RestrictedHeisenberg p F m lam) y), diffMem y⟩) =
          y - heisenbergH2Section p F lam hm
            (secondForget p F (RestrictedHeisenberg p F m lam) y) :=
        congrArg Subtype.val (eFr.apply_symm_apply ⟨_, diffMem y⟩)
      exact happ.trans hdiff }

/-- Index type for the explicit basis of `H^2_*(h_m^λ)` (`H2BasisPair m ⊕ Fin (2 * m + 1)`). -/
abbrev H2StarBasisIdx (m : ℕ) := H2BasisPair m ⊕ Fin (2 * m + 1)

/-- For `1 ≤ m`, the cardinality of `H2StarBasisIdx m` is `2 * m ^ 2 + m`. -/
theorem card_H2StarBasisIdx (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (H2StarBasisIdx m) = 2 * m ^ 2 + m := by
  rw [Fintype.card_sum, card_H2BasisPair m hm, Fintype.card_fin]
  have h1 : m + 1 ≤ 2 * m ^ 2 := by nlinarith
  omega

/-- **Main theorem (explicit basis, repaired for `2 ≤ m`)**: for every prime `p`, commutative ring
`F` of characteristic `p`, `2 ≤ m`, and linear form `lam : Module.Dual F (Heisenberg F m)`, the
classes `[(e^{s,t}, \widetilde{e^{s,t}})]` (`(s, t) ∈ H2BasisPair m`) together with
`[(0, ē^i)]` (`1 ≤ i ≤ 2m + 1`) form an `F`-basis of `H^2_*(h_m^λ)`. -/
noncomputable def maintheorem_basis (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p]
    {m : ℕ} (lam : Module.Dual F (Heisenberg F m)) (hm : 2 ≤ m) :
    Module.Basis (H2StarBasisIdx m) F
      (RestrictedSecondCohomology p F (RestrictedHeisenberg p F m lam)) :=
  ((heisenbergH2Basis p F lam hm).prod (frobeniusDualBasis_heisenberg p F m lam)).map
    (restrictedSecondCohomologyEquivProd p F lam hm).symm

@[simp]
theorem maintheorem_basis_inl {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F] [CharP F p]
    {m : ℕ} {lam : Module.Dual F (Heisenberg F m)} (hm : 2 ≤ m) (q : H2BasisPair m) :
    maintheorem_basis p F lam hm (Sum.inl q) =
      restrictedSecondCohomologyMk p F (RestrictedHeisenberg p F m lam)
        (basisRestrictedTwoCocycle p F m lam q.1.1 q.1.2) := by
  rw [maintheorem_basis, Module.Basis.map_apply, Module.Basis.prod_apply]
  change heisenbergH2Section p F lam hm (heisenbergH2Basis p F lam hm q) +
      frobeniusToSecond p F (RestrictedHeisenberg p F m lam) 0 = _
  rw [heisenbergH2Section_basis, map_zero, add_zero]

@[simp]
theorem maintheorem_basis_inr {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F] [CharP F p]
    {m : ℕ} {lam : Module.Dual F (Heisenberg F m)} (hm : 2 ≤ m) (i : Fin (2 * m + 1)) :
    maintheorem_basis p F lam hm (Sum.inr i) =
      frobeniusToSecond p F (RestrictedHeisenberg p F m lam)
        (frobeniusDualBasis_heisenberg p F m lam i) := by
  rw [maintheorem_basis, Module.Basis.map_apply, Module.Basis.prod_apply]
  change heisenbergH2Section p F lam hm 0 +
      frobeniusToSecond p F (RestrictedHeisenberg p F m lam)
        (frobeniusDualBasis_heisenberg p F m lam i) = _
  rw [map_zero, zero_add]

/-- **Main theorem (dimension formula, repaired for `2 ≤ m`)**: over any field `F` of prime
characteristic `p`, for `2 ≤ m` and any `lam : Module.Dual F (Heisenberg F m)`,
`dim_F H^2_*(h_m^λ) = 2 * m ^ 2 + m`. -/
theorem maintheorem_finrank (p : ℕ) (F : Type*) [Fact p.Prime] [Field F] [CharP F p] {m : ℕ}
    (lam : Module.Dual F (Heisenberg F m)) (hm : 2 ≤ m) :
    Module.finrank F (RestrictedSecondCohomology p F (RestrictedHeisenberg p F m lam)) =
      2 * m ^ 2 + m := by
  rw [Module.finrank_eq_card_basis (maintheorem_basis p F lam hm),
    card_H2StarBasisIdx m (by omega)]

end MainTheorem

/-! ### Part 5: Erratum 5 (Part 2) — Dimension Counterexample at `m = 1` -/

section Erratum5Dimension

private theorem connectingDelta_eq_zero_of_two_lt_of_lam_zero (p : ℕ) (F : Type*)
    [Fact p.Prime] [CommRing F] [CharP F p] (hp : 2 < p) (m : ℕ) :
    connectingDelta p F (RestrictedHeisenberg p F m 0) = 0 := by
  apply LieModule.Cohomology.secondCohomology_hom_ext
  intro c
  apply LinearMap.ext
  intro g
  apply Subtype.ext
  apply (toDual F (RestrictedHeisenberg p F m 0)).injective
  ext h
  rw [connectingDelta_formula_of_two_lt hp c g h]
  simp

/-- Over `ZMod 3`, the connecting homomorphism `Δ` on the `3`-dimensional restricted Heisenberg Lie
algebra `h_1^0(3)` (`m = 1, λ = 0`) vanishes identically. -/
theorem erratum5_connectingDelta_eq_zero_h1_zero_zmod3 :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    connectingDelta 3 (ZMod 3) (RestrictedHeisenberg 3 (ZMod 3) 1 0) = 0 := by
  intro _
  exact connectingDelta_eq_zero_of_two_lt_of_lam_zero 3 (ZMod 3) (by decide) 1

/-- **Erratum 5 dimension counterexample (`m = 1`)**: over `ZMod 3`, the restricted second
cohomology of `h_1^0(3)` has dimension `5`. -/
theorem erratum5_finrank_h1_zero_zmod3 :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Module.finrank (ZMod 3)
        (RestrictedSecondCohomology 3 (ZMod 3) (RestrictedHeisenberg 3 (ZMod 3) 1 0)) = 5 := by
  intro _
  rw [finrank_restrictedSecondCohomology_eq 3 (ZMod 3) (RestrictedHeisenberg 3 (ZMod 3) 1 0)
      (pSpan_le_derivedSeries_heisenberg 3 (ZMod 3) 0 le_rfl)
      erratum5_connectingDelta_eq_zero_h1_zero_zmod3,
    finrank_frobeniusHom_heisenberg 3 (ZMod 3) 1 0,
    finrank_scalarSecondCohomology_heisenberg_one 3 (ZMod 3) 0]

/-- Refutation of the unguarded `m ≥ 1` dimension formula `2m^2 + m`: at `m = 1` over `ZMod 3`
with `λ = 0`, `dim H^2_*(h_1^0(3)) = 5 ≠ 2 * 1 ^ 2 + 1`. -/
theorem erratum5_finrank_h1_zero_zmod3_ne :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Module.finrank (ZMod 3)
        (RestrictedSecondCohomology 3 (ZMod 3) (RestrictedHeisenberg 3 (ZMod 3) 1 0)) ≠
      2 * 1 ^ 2 + 1 := by
  intro _
  rw [erratum5_finrank_h1_zero_zmod3]
  decide

end Erratum5Dimension

end Papers.arxiv_2402_14249
