module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, W. Stephen Wilson, "The
   cohomology of the connective spectra for {K}-theory revisited", arXiv:2401.06615,
   https://arxiv.org/abs/2401.06615. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06615.BSpinModel

/-!
# Injectivity of the Davis–Wilson Basis for $H^*(bo) = \mathcal{A}//\mathcal{A}_1$

Proves that the Davis–Wilson admissible Steenrod monomials indexed by `boIndex` have linearly
independent images under `boToBSpinThom : a1Quot →ₗ[ModTwoSteenrodAlgebra] bspinThom` by
establishing leading-monomial uniqueness in `MvPolynomial ℕ (ZMod 2)` via Thom's lemma and
`thomMonoLT`, and deduces linear independence and nonvanishing in $H^*(bo)$.

## Main declarations

- `boIndex`, `boIndex_nil`, `boBasisPred_mem_ge_four`: basis index subtype for $H^*(bo)$.
- `bspinNormMap`, `bspinNormMap_def`, `bspinNormMap_bspinThomMk`: normalized polynomial map
  `bspinThom →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2)`.
- `coeff_wordMonom_bspinNormMap_boToBSpinThom`,
  `coeff_bspinNormMap_boToBSpinThom_eq_zero_of_thomMonoLT`: leading-monomial properties in
  `thomMonoLT`.
- `linearIndependent_boToBSpinThom`, `boBasis_linearIndependent`, `boBasis_ne_zero`,
  `steenrodHopfQuotMap_a1_one_ne_zero`, `steenrodHopfQuotMap_a1_sq4_ne_zero`: injectivity and
  explicit nonvanishing witnesses.

## Source correspondence

`final.tex:543-600` (`arXiv:2401.06615`, NYJM 30 (2024), 513–520):
- Section 3 (`final.tex:543-600`, proof of injectivity for Theorem `\label{main}`):
  `bspinNormMap`, leading-monomial characterization via `lemma_thom`,
  `linearIndependent_boToBSpinThom`, `boBasis_linearIndependent`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06615

open AlgebraicTopology PaperLib.AlgebraicTopology MvPolynomial DirectSum
open scoped AlgebraicTopology

/-! ### Basis Index Type for $H^*(bo)$ -/

/-- Davis–Wilson basis index subtype for $H^*(bo) = \mathcal{A}//\mathcal{A}_1$. -/
abbrev boIndex : Type :=
  {I : AdmissibleSqIndex // boBasisPred I}

/-- The empty basis index `[]` (representing `[1]`) in `boIndex`. -/
def boIndex_nil : boIndex :=
  ⟨⟨[], isAdmissibleMultiIndex_nil 2⟩, boBasisPred_nil⟩

/-- The underlying list of `boIndex_nil` is `[]`. -/
@[simp, grind =]
theorem boIndex_nil_val : boIndex_nil.1.1 = [] := by
  rw [boIndex_nil]

/-- Every entry `i` in an admissible index satisfying `boBasisPred I` satisfies
`4 ≤ i ∧ ¬ isPowTwoAddOne i`. -/
theorem boBasisPred_mem_ge_four {I : AdmissibleSqIndex} (hI : boBasisPred I) :
    ∀ i ∈ I.1, 4 ≤ i ∧ ¬ isPowTwoAddOne i := by
  rw [boBasisPred_iff] at hI
  intro i hi
  rcases hlst : I.1.getLast? with _ | l
  · exact absurd hi (by simp [List.getLast?_eq_none_iff.mp hlst])
  · exact ⟨le_trans (hI.2 l hlst) (le_of_mem_of_getLast?_admissible I.2 hi hlst), hI.1 i hi⟩

/-! ### Normalized Polynomial Image and Leading Monomials -/

/-- Composite `ZMod 2`-linear map `bspinThom →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2)` identifying the
Thom $\mathcal{A}$-module $U \cdot H^*(BSpin)$ inside $\mathbb{F}_2[w_1, w_2, \dots]$. -/
def bspinNormMap : bspinThom →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  normLift.toLinearMap.comp bspinThomToMv

/-- Definitional unfolding of `bspinNormMap`. -/
lemma bspinNormMap_def : bspinNormMap = normLift.toLinearMap.comp bspinThomToMv := by
  rw [bspinNormMap]

/-- Evaluation of `bspinNormMap` on a quotient element `bspinThomMk u`. -/
@[simp]
theorem bspinNormMap_bspinThomMk (u : SymmetricThom) :
    bspinNormMap (bspinThomMk u) =
      normLift (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal u.toSymm)) := by
  rw [bspinNormMap_def, LinearMap.comp_apply, bspinThomToMv_bspinThomMk, AlgHom.toLinearMap_apply]

/-- Image of `[steenrodWord I]` under `boToBSpinThom` is `bspinThomMk (thomWord I thomClass)`. -/
theorem boToBSpinThom_mk_steenrodWord (I : List ℕ) :
    boToBSpinThom (steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I)) =
      bspinThomMk (thomWord I thomClass) := by
  rw [boToBSpinThom_mk, bspinThomClass_def, ← map_smul, smul_symmetricThom_eq, thomWord_def]

/-- Leading-term decomposition of `bspinNormMap (boToBSpinThom [Sq^I])` for `I : boIndex`. -/
theorem bspinNormMap_boToBSpinThom_eq (I : boIndex) :
    bspinNormMap (boToBSpinThom (steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1))) =
      MvPolynomial.monomial (wordMonom I.1.1) 1 +
        normLift (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal (thomRemainder I.1))) := by
  have hthom : (thomWord I.1.1 thomClass).toSymm = symmWWord I.1.1 + thomRemainder I.1 := by
    have h := congrArg SymmetricThom.toSymm (lemma_thom I.1)
    rwa [toSymm_thomMul, toSymm_thomClass, mul_one] at h
  rw [boToBSpinThom_mk_steenrodWord, bspinNormMap_bspinThomMk, hthom, map_add, map_add, map_add,
    normLift_bspinAlgEquiv_symmWWord_of_boBasisPred I.2, symmToMv_symmWWord]

/-- For every `I : boIndex`, the coefficient of `wordMonom I.1.1` in
`bspinNormMap (boToBSpinThom [Sq^I])` equals `1`. -/
theorem coeff_wordMonom_bspinNormMap_boToBSpinThom (I : boIndex) :
    (bspinNormMap
      (boToBSpinThom (steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1)))).coeff
        (wordMonom I.1.1) = 1 := by
  rw [bspinNormMap_boToBSpinThom_eq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hrem0 :
      (normLift (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal (thomRemainder I.1)))).coeff
        (wordMonom I.1.1) = 0 := by
    rw [← MvPolynomial.notMem_support_iff]
    intro hm
    exact thomMonoLT_irrefl _
      (thomMonoLT_bspinNorm_lt (thomRemainder I.1) (thomMonoLT_thomRemainder I.1) _ hm)
  rw [hrem0, add_zero]

/-- For every `I : boIndex`, every monomial strictly above `wordMonom I.1.1` in `thomMonoLT`
has coefficient `0` in `bspinNormMap (boToBSpinThom [Sq^I])`. -/
theorem coeff_bspinNormMap_boToBSpinThom_eq_zero_of_thomMonoLT (I : boIndex) {μ : ℕ →₀ ℕ}
    (hμ : thomMonoLT (wordMonom I.1.1) μ) :
    (bspinNormMap
      (boToBSpinThom (steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1)))).coeff
        μ = 0 := by
  rw [bspinNormMap_boToBSpinThom_eq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MvPolynomial.coeff_monomial]
  have hne : wordMonom I.1.1 ≠ μ := by
    rintro rfl
    exact thomMonoLT_irrefl _ hμ
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add, ← MvPolynomial.notMem_support_iff]
  intro hm
  exact thomMonoLT_irrefl _ (thomMonoLT_trans hμ
    (thomMonoLT_bspinNorm_lt (thomRemainder I.1) (thomMonoLT_thomRemainder I.1) μ hm))

/-! ### Linear Independence and Nonvanishing in $H^*(bo)$ -/

/-- The images of the Davis–Wilson basis elements under `boToBSpinThom` are `ZMod 2`-linearly
independent in $U \cdot H^*(BSpin)$. -/
theorem linearIndependent_boToBSpinThom :
    LinearIndependent (ZMod 2)
      (fun I : boIndex ↦
        boToBSpinThom (steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1))) := by
  classical
  let f : boIndex → MvPolynomial ℕ (ZMod 2) := fun I ↦
    bspinNormMap (boToBSpinThom (steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1)))
  suffices hf : LinearIndependent (ZMod 2) f from
    LinearIndependent.of_comp bspinNormMap hf
  rw [linearIndependent_iff']
  intro s c hsum I hI
  by_contra hcI
  let t : Finset boIndex := s.filter (fun J ↦ c J ≠ 0)
  have ht_ne : t.Nonempty := ⟨I, Finset.mem_filter.mpr ⟨hI, hcI⟩⟩
  have htsum : ∑ J ∈ t, f J = 0 := by
    have hsplit : ∑ J ∈ t, c J • f J = ∑ J ∈ s, c J • f J := by
      refine Finset.sum_subset (Finset.filter_subset _ s) fun J hJs hJt ↦ ?_
      have hc0 : c J = 0 := by
        by_contra hcJ
        exact hJt (Finset.mem_filter.mpr ⟨hJs, hcJ⟩)
      rw [hc0, zero_smul]
    rw [hsum] at hsplit
    rw [← hsplit]
    refine Finset.sum_congr rfl fun J hJt ↦ ?_
    have hc1 : c J = 1 :=
      (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (c J) |>.resolve_left
        (Finset.mem_filter.mp hJt).2
    rw [hc1, one_smul]
  let M : Finset (ℕ →₀ ℕ) := t.image (fun J : boIndex ↦ wordMonom J.1.1)
  have hM_ne : M.Nonempty := ht_ne.image _
  obtain ⟨μ₀, hμ₀M, hmax⟩ := exists_max_thomMonoLT M hM_ne
  obtain ⟨J₀, hJ₀t, hJ₀eq⟩ := Finset.mem_image.mp hμ₀M
  have hcoeff_zero : (∑ J ∈ t, f J).coeff μ₀ = 0 := by
    rw [htsum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hcoeff_sum : (∑ J ∈ t, f J).coeff μ₀ = 1 := by
    change (MvPolynomial.lcoeff (ZMod 2) μ₀) (∑ J ∈ t, f J) = 1
    rw [map_sum]
    simp only [MvPolynomial.lcoeff_apply]
    rw [← Finset.add_sum_erase t (fun J ↦ (f J).coeff μ₀) hJ₀t]
    have hlead : (f J₀).coeff μ₀ = 1 := by
      rw [← hJ₀eq]
      exact coeff_wordMonom_bspinNormMap_boToBSpinThom J₀
    have hrest : ∑ J ∈ t.erase J₀, (f J).coeff μ₀ = 0 := by
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      rw [Finset.mem_erase] at hJ
      have hne_mon : wordMonom J.1.1 ≠ μ₀ := by
        intro heq
        rw [← hJ₀eq] at heq
        exact hJ.1 (Subtype.ext (wordMonom_injective_of_admissible heq))
      have hlt : thomMonoLT (wordMonom J.1.1) μ₀ :=
        hmax _ (Finset.mem_image_of_mem _ hJ.2) hne_mon
      rw [← hJ₀eq] at hlt ⊢
      exact coeff_bspinNormMap_boToBSpinThom_eq_zero_of_thomMonoLT J hlt
    rw [hlead, hrest, add_zero]
  exact zero_ne_one (hcoeff_zero.symm.trans hcoeff_sum)

/-- The Davis–Wilson admissible Steenrod monomials indexed by `boIndex` are `ZMod 2`-linearly
independent in $H^*(bo) = \mathcal{A}//\mathcal{A}_1$. -/
theorem boBasis_linearIndependent :
    LinearIndependent (ZMod 2)
      (fun I : boIndex ↦ steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1)) :=
  LinearIndependent.of_comp (boToBSpinThom.restrictScalars (ZMod 2))
    linearIndependent_boToBSpinThom

/-- Every Davis–Wilson basis element `[Sq^I]` (`I : boIndex`) is nonzero in $H^*(bo)$. -/
theorem boBasis_ne_zero (I : boIndex) :
    steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1) ≠ 0 :=
  boBasis_linearIndependent.ne_zero I

/-- In $H^*(bo) = \mathcal{A}//\mathcal{A}_1$, the unit class `[1]` is nonzero. -/
theorem steenrodHopfQuotMap_a1_one_ne_zero :
    steenrodHopfQuotMap (steenrodSubalgAn 1) 1 ≠ 0 := by
  simpa [boIndex_nil_val] using boBasis_ne_zero boIndex_nil

/-- In $H^*(bo) = \mathcal{A}//\mathcal{A}_1$, `[Sq^4]` is nonzero. -/
theorem steenrodHopfQuotMap_a1_sq4_ne_zero :
    steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodSqGen 4) ≠ 0 := by
  have hadm4 : IsAdmissibleMultiIndex 2 [4] :=
    (isAdmissibleMultiIndex_singleton_iff 2 4).mpr ⟨by omega, isAdmissibleMod_two 4⟩
  have hbo4 : boBasisPred ⟨[4], hadm4⟩ := by
    rw [boBasisPred_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [List.mem_singleton] at hi
      subst hi
      decide
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hi
      omega
  have hne := boBasis_ne_zero ⟨⟨[4], hadm4⟩, hbo4⟩
  simpa [steenrodWord_singleton] using hne

end Papers.arxiv_2401_06615
