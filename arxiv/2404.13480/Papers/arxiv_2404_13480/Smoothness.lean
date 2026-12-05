module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13480.Basic
public import Papers.arxiv_2404_13480.StoneExtensions
public import Papers.arxiv_2404_13480.Witnesses
public import Papers.arxiv_2404_13480.UltrafilterFrame
public import Papers.arxiv_2404_13480.TFrameRepresentation
public import Papers.arxiv_2404_13480.CanonicalExtension

/-!
# Smoothness and Non-Smoothness of the Conditional Operator

This module formalizes the smoothness example and non-smoothness theorem at the end of
Section 2.2 of *Conditional algebras* (Sergio Celani, Rafał Gruszczyński, and Paula Menchón,
`arXiv:2404.13480`, 2025-02-27):

1. **Smoothness of `TrivialCondAlgebra`**: proves `condiSigma = condiPi` on every
   `TrivialCondAlgebra A` (`Example 2.16`), witnessed on `TrivialCondAlgebra (Bool × Bool)`.
2. **Non-smoothness in $\mathsf{CA}$**: proves `NatPowCondAlgebra` fails smoothness (`Theorem 2.17`)
   via the non-closed set `evenPrincipalSet` of even principal ultrafilters, witnessing
   `natPowPrincipal 3 ∉ condiSigma evenPrincipalSet evenPrincipalSet` while
   `condiPi evenPrincipalSet evenPrincipalSet = Set.univ`.

## Main declarations

- `Papers.arxiv_2404_13480.TrivialCondAlgebra.fullTCondi_ultrafilterRel_trivialCondAlgebra`,
  `TrivialCondAlgebra.condiPi_trivialCondAlgebra`,
  `TrivialCondAlgebra.condiSigma_trivialCondAlgebra`,
  `TrivialCondAlgebra.isSmooth_trivialCondAlgebra`,
  `TrivialCondAlgebra.boolProd_smooth_witness`
- `NatPowCondAlgebra.natPowPrincipal`, `NatPowCondAlgebra.evenPrincipalSet`,
  `NatPowCondAlgebra.fullTCondi_ultrafilterRel_natPowCondAlgebra_self`,
  `NatPowCondAlgebra.not_isClosed_evenPrincipalSet`,
  `NatPowCondAlgebra.natPowPrincipal_three_notMem_condiSigma`,
  `NatPowCondAlgebra.condiSigma_evenPrincipalSet_ne_condiPi`
- `ConditionalAlgebra.exists_condi_not_smooth`, `ConditionalAlgebra.exists_not_isSmooth`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27),
Section 2.2 (lines 665–703):

- Example 2.16 (lines 665–675): `TrivialCondAlgebra.fullTCondi_ultrafilterRel_trivialCondAlgebra`,
  `TrivialCondAlgebra.condiPi_trivialCondAlgebra`,
  `TrivialCondAlgebra.condiSigma_trivialCondAlgebra`,
  `TrivialCondAlgebra.isSmooth_trivialCondAlgebra`, `TrivialCondAlgebra.boolProd_smooth_witness`.
- Theorem 2.17 (lines 679–702): `NatPowCondAlgebra.natPowPrincipal`,
  `NatPowCondAlgebra.evenPrincipalSet`,
  `NatPowCondAlgebra.fullTCondi_ultrafilterRel_natPowCondAlgebra_self`,
  `NatPowCondAlgebra.not_isClosed_evenPrincipalSet`,
  `NatPowCondAlgebra.natPowPrincipal_three_notMem_condiSigma`,
  `ConditionalAlgebra.exists_condi_not_smooth`, `ConditionalAlgebra.exists_not_isSmooth`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

namespace TrivialCondAlgebra

open scoped ConditionalAlgebra

/-- On `TrivialCondAlgebra A`,
`TFrame.fullTCondi (ultrafilterRel (TrivialCondAlgebra A)) U V = V`. -/
@[simp, grind =]
theorem fullTCondi_ultrafilterRel_trivialCondAlgebra {A : Type*} [BooleanAlgebra A]
    (U V : Set (StoneSpectrum (TrivialCondAlgebra A))) :
    TFrame.fullTCondi (ConditionalAlgebra.ultrafilterRel (TrivialCondAlgebra A)) U V = V := by
  ext u
  rw [TFrame.mem_fullTCondi_iff]
  refine ⟨fun h ↦ ?_, fun hu Z _ v hrel ↦ ?_⟩
  · have hrel : ConditionalAlgebra.ultrafilterRel (TrivialCondAlgebra A) u ∅ u := by
      rw [← closedOfPFilter_top, ultrafilterRel_closedOfPFilter_iff_eq]
    exact h ∅ (Set.empty_subset U) u hrel
  · obtain ⟨F, rfl, hle⟩ := hrel
    exact ((ultrafilterRel_closedOfPFilter_iff_eq u v F).mp ⟨F, rfl, hle⟩) ▸ hu

/-- On `TrivialCondAlgebra A`, `condiPi U V = V`. -/
@[simp, grind =]
theorem condiPi_trivialCondAlgebra {A : Type*} [BooleanAlgebra A]
    (U V : Set (StoneSpectrum (TrivialCondAlgebra A))) :
    ConditionalAlgebra.condiPi U V = V := by
  rw [← ConditionalAlgebra.fullTCondi_ultrafilterRel_eq_condiPi,
    fullTCondi_ultrafilterRel_trivialCondAlgebra]

/-- On `TrivialCondAlgebra A`, `condiSigma U V = V`. -/
@[simp, grind =]
theorem condiSigma_trivialCondAlgebra {A : Type*} [BooleanAlgebra A]
    (U V : Set (StoneSpectrum (TrivialCondAlgebra A))) :
    ConditionalAlgebra.condiSigma U V = V := by
  refine Set.Subset.antisymm ?_ fun u hu ↦ ?_
  · calc ConditionalAlgebra.condiSigma U V ⊆ ConditionalAlgebra.condiPi U V :=
        ConditionalAlgebra.condiSigma_subset_condiPi U V
      _ = V := condiPi_trivialCondAlgebra U V
  · refine ConditionalAlgebra.mem_condiSigma_iff_exists_condiSigmaRel.mpr
      ⟨∅, {u}, ⟨⊤, u.toPFilter, ?_, ?_, fun _ _ b hb ↦ ?_⟩, ?_⟩
    · rw [complPFilter_top, closedOfPFilter_top]
    · rw [closedOfPFilter_singleton]
    · simpa [condi_eq] using hb
    · simp [hu]

/-- Every `TrivialCondAlgebra A` satisfies `condiSigma U V = condiPi U V`. -/
theorem condiSigma_eq_condiPi_trivialCondAlgebra {A : Type*} [BooleanAlgebra A]
    (U V : Set (StoneSpectrum (TrivialCondAlgebra A))) :
    ConditionalAlgebra.condiSigma U V = ConditionalAlgebra.condiPi U V := by
  rw [condiSigma_trivialCondAlgebra, condiPi_trivialCondAlgebra]

/-- Every `TrivialCondAlgebra A` is smooth (`ConditionalAlgebra.IsSmooth`). -/
theorem isSmooth_trivialCondAlgebra (A : Type*) [BooleanAlgebra A] :
    ConditionalAlgebra.IsSmooth (TrivialCondAlgebra A) :=
  condiSigma_eq_condiPi_trivialCondAlgebra

/-- Concrete non-degenerate smoothness witness on `TrivialCondAlgebra (Bool × Bool)`. -/
theorem boolProd_smooth_witness :
    trivialBoolProdFst ≠ trivialBoolProdSnd ∧
      ConditionalAlgebra.condiSigma ({trivialBoolProdFst} : Set _) {trivialBoolProdSnd} =
        ConditionalAlgebra.condiPi {trivialBoolProdFst} {trivialBoolProdSnd} ∧
      ConditionalAlgebra.condiPi
          ({trivialBoolProdFst} : Set (StoneSpectrum (TrivialCondAlgebra (Bool × Bool))))
          {trivialBoolProdSnd} = {trivialBoolProdSnd} ∧
      ({trivialBoolProdSnd} : Set (StoneSpectrum (TrivialCondAlgebra (Bool × Bool)))) ≠ ∅ ∧
      ({trivialBoolProdSnd} : Set (StoneSpectrum (TrivialCondAlgebra (Bool × Bool)))) ≠
        Set.univ := by
  have hne : trivialBoolProdFst ≠ trivialBoolProdSnd := boolProd_ultrafilterFrame_witness.1
  refine ⟨hne, condiSigma_eq_condiPi_trivialCondAlgebra _ _, condiPi_trivialCondAlgebra _ _,
    Set.singleton_ne_empty _, fun huniv ↦ hne ?_⟩
  have hmem : trivialBoolProdFst ∈
      ({trivialBoolProdSnd} : Set (StoneSpectrum (TrivialCondAlgebra (Bool × Bool)))) := by
    rw [huniv]; trivial
  exact hmem

end TrivialCondAlgebra

namespace NatPowCondAlgebra

open scoped ConditionalAlgebra

private lemma le_iff_ofSet_symm_subset {P Q : NatPowCondAlgebra} :
    P ≤ Q ↔ ofSet.symm P ⊆ ofSet.symm Q := Iff.rfl

/-- Principal ultrafilter `natPowPrincipal n` on `NatPowCondAlgebra` generated by `{n}`:
`P ∈ natPowPrincipal n ↔ n ∈ P`. -/
def natPowPrincipal (n : ℕ) : StoneSpectrum NatPowCondAlgebra where
  toPFilter := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {P : NatPowCondAlgebra | n ∈ ofSet.symm P})
      ⟨⊤, trivial⟩
      (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩)
      (fun hUV hU ↦ hUV hU)
  isPrime := ⟨⟨fun _ _ hUV hV hU ↦ hV (hUV hU), ⟨⊥, id⟩,
    fun U hU V hV ↦ ⟨U ⊔ V, fun hUV ↦ hUV.elim hU hV, le_sup_left, le_sup_right⟩⟩⟩

@[simp, grind =]
lemma mem_natPowPrincipal_iff {n : ℕ} {P : NatPowCondAlgebra} :
    P ∈ natPowPrincipal n ↔ n ∈ ofSet.symm P := Iff.rfl

/-- Membership of `ofSet S` in `natPowPrincipal n`. -/
lemma mem_natPowPrincipal_ofSet_iff {n : ℕ} {S : Set ℕ} :
    ofSet S ∈ natPowPrincipal n ↔ n ∈ S := Iff.rfl

/-- The set $E = \{\uparrow \{e\} : e \in \mathbb{E}\}$ of even principal ultrafilters in
`StoneSpectrum NatPowCondAlgebra`. -/
def evenPrincipalSet : Set (StoneSpectrum NatPowCondAlgebra) :=
  {u | ∃ n : ℕ, Even n ∧ u = natPowPrincipal n}

/-- Definitional unfolding of `NatPowCondAlgebra.evenPrincipalSet`. -/
lemma evenPrincipalSet_def :
    evenPrincipalSet =
      {u : StoneSpectrum NatPowCondAlgebra | ∃ n : ℕ, Even n ∧ u = natPowPrincipal n} :=
  rfl

@[simp, grind =]
lemma mem_evenPrincipalSet_iff {u : StoneSpectrum NatPowCondAlgebra} :
    u ∈ evenPrincipalSet ↔ ∃ n : ℕ, Even n ∧ u = natPowPrincipal n := Iff.rfl

/-- For every subset `E` of `StoneSpectrum NatPowCondAlgebra`,
`TFrame.fullTCondi (ultrafilterRel NatPowCondAlgebra) E E = Set.univ`. -/
theorem fullTCondi_ultrafilterRel_natPowCondAlgebra_self
    (E : Set (StoneSpectrum NatPowCondAlgebra)) :
    TFrame.fullTCondi (ConditionalAlgebra.ultrafilterRel NatPowCondAlgebra) E E = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun u ↦ TFrame.mem_fullTCondi_iff.mpr fun Y hYE v hrel ↦ ?_
  obtain ⟨F, rfl, hle⟩ := hrel
  refine hYE fun P hPF ↦ hle ⟨P, hPF, ?_⟩
  have hPP : P ▷ P = ⊤ := by
    rw [← Equiv.apply_symm_apply ofSet P, condi_ofSet, natPowCond_self]
    rfl
  change P ▷ P ∈ u
  rw [hPP]
  exact u.top_mem

/-- On `NatPowCondAlgebra`, `condiPi E E = Set.univ` for every `E`. -/
theorem condiPi_natPowCondAlgebra_self (E : Set (StoneSpectrum NatPowCondAlgebra)) :
    ConditionalAlgebra.condiPi E E = Set.univ := by
  rw [← ConditionalAlgebra.fullTCondi_ultrafilterRel_eq_condiPi,
    fullTCondi_ultrafilterRel_natPowCondAlgebra_self]

/-- There exists a non-principal ultrafilter in `StoneSpectrum NatPowCondAlgebra` containing
`ofSet evenSet` that does not belong to `evenPrincipalSet`. -/
theorem exists_mem_basicSet_evenSet_notMem_evenPrincipalSet :
    ∃ w ∈ StoneSpectrum.basicSet (ofSet evenSet), w ∉ evenPrincipalSet := by
  let FcofinEven : Order.PFilter NatPowCondAlgebra := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {P : NatPowCondAlgebra | (evenSet \ ofSet.symm P).Finite})
      ⟨⊤, by
        have huniv : ofSet.symm (⊤ : NatPowCondAlgebra) = Set.univ := rfl
        rw [Set.mem_ofPred_eq, huniv, Set.sdiff_univ]
        exact Set.finite_empty⟩
      (fun P hP Q hQ ↦ ⟨P ⊓ Q, by
        have hPQ : ofSet.symm (P ⊓ Q) = ofSet.symm P ∩ ofSet.symm Q := rfl
        rw [Set.mem_ofPred_eq, hPQ, Set.sdiff_inter]
        exact hP.union hQ, inf_le_left, inf_le_right⟩)
      (fun {P Q} hPQ hP ↦ Set.Finite.subset hP (Set.sdiff_subset_sdiff_right hPQ))
  have hevenInf : evenSet.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
      (fun _ _ h ↦ Nat.mul_left_cancel (by decide) h) (fun k ↦ ⟨k, two_mul k⟩)
  have hdisj : Disjoint (FcofinEven : Set NatPowCondAlgebra)
      (Order.Ideal.principal (ofSet evenSet)ᶜ : Set NatPowCondAlgebra) := by
    rw [Set.disjoint_left]
    intro P hP hPc
    have hPc' : ofSet.symm P ⊆ evenSetᶜ := Order.Ideal.mem_principal.mp hPc
    have hdiff : evenSet \ ofSet.symm P = evenSet :=
      Set.Subset.antisymm Set.sdiff_subset fun _ hn ↦ ⟨hn, fun hP' ↦ hPc' hP' hn⟩
    have hfin : (evenSet \ ofSet.symm P).Finite := hP
    rw [hdiff] at hfin
    exact hevenInf hfin
  obtain ⟨P, hP, hFP, hPI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  let w : StoneSpectrum NatPowCondAlgebra := ⟨P, hP⟩
  refine ⟨w, ?_, ?_⟩
  · rw [StoneSpectrum.mem_basicSet]
    by_contra hnot
    rw [← w.compl_mem_iff] at hnot
    exact Set.disjoint_right.mp hPI Order.Ideal.mem_principal_self hnot
  · rintro ⟨n, -, hn⟩
    let Q : NatPowCondAlgebra := ofSet (evenSet \ {n})
    have hQ : Q ∈ FcofinEven := by
      change (evenSet \ (evenSet \ {n})).Finite
      exact (Set.finite_singleton n).subset fun x ⟨hxE, hxn⟩ ↦ by
        by_contra hxne
        exact hxn ⟨hxE, hxne⟩
    have hQw : Q ∈ w := hFP hQ
    rw [hn, mem_natPowPrincipal_ofSet_iff] at hQw
    exact hQw.2 rfl

/-- `pfilterOfSet evenPrincipalSet` equals the principal filter generated by `ofSet evenSet`. -/
theorem pfilterOfSet_evenPrincipalSet :
    pfilterOfSet evenPrincipalSet = Order.PFilter.principal (ofSet evenSet) := by
  refine SetLike.ext fun P ↦ ?_
  rw [mem_pfilterOfSet, Order.PFilter.mem_principal, le_iff_ofSet_symm_subset,
    Equiv.symm_apply_apply]
  refine ⟨fun h n hn ↦ ?_, fun h u hu ↦ ?_⟩
  · have hmem : natPowPrincipal n ∈ StoneSpectrum.basicSet P :=
      h (mem_evenPrincipalSet_iff.mpr ⟨n, hn, rfl⟩)
    exact StoneSpectrum.mem_basicSet.mp hmem
  · obtain ⟨n, hn, rfl⟩ := mem_evenPrincipalSet_iff.mp hu
    exact StoneSpectrum.mem_basicSet.mpr (mem_natPowPrincipal_iff.mpr (h hn))

/-- `evenPrincipalSet` is not closed in `StoneSpectrum NatPowCondAlgebra`. -/
theorem not_isClosed_evenPrincipalSet : ¬ IsClosed evenPrincipalSet := by
  intro hcl
  obtain ⟨w, hwE, hwNot⟩ := exists_mem_basicSet_evenSet_notMem_evenPrincipalSet
  have heq : evenPrincipalSet = StoneSpectrum.basicSet (ofSet evenSet) := by
    rw [← closedOfPFilter_principal, ← pfilterOfSet_evenPrincipalSet]
    exact (closedOfPFilter_pfilterOfSet_of_isClosed hcl).symm
  exact hwNot (heq ▸ hwE)

/-- `evenPrincipalSet` is not equal to `StoneSpectrum.basicSet C` for any
`C : NatPowCondAlgebra`. -/
theorem evenPrincipalSet_ne_basicSet (C : NatPowCondAlgebra) :
    evenPrincipalSet ≠ StoneSpectrum.basicSet C := fun h ↦
  not_isClosed_evenPrincipalSet (h ▸ StoneSpectrum.isClosed_basicSet C)

/-- On `NatPowCondAlgebra`, `natPowPrincipal 3` does not belong to
`condiSigma evenPrincipalSet evenPrincipalSet`. -/
theorem natPowPrincipal_three_notMem_condiSigma :
    natPowPrincipal 3 ∉ ConditionalAlgebra.condiSigma evenPrincipalSet evenPrincipalSet := by
  intro hmem
  obtain ⟨Z, Y, ⟨I, F, rfl, rfl, hIF⟩, hemp⟩ :=
    ConditionalAlgebra.mem_condiSigma_iff_exists_condiSigmaRel.mp hmem
  have hle : ∀ P ∈ I, ∀ Q ∈ F, P ≤ Q := by
    intro P hPI Q hQF
    have h3 : 3 ∈ ofSet.symm (P ▷ Q) := mem_natPowPrincipal_iff.mp (hIF P hPI Q hQF)
    rw [ofSet_symm_condi] at h3
    rw [le_iff_ofSet_symm_subset]
    by_contra hnot
    by_cases hE : evenSet ⊆ ofSet.symm P
    · rw [natPowCond_of_not_subset_of_evenSet_subset hnot hE] at h3
      exact h3
    · rw [natPowCond_of_not_subset_of_not_evenSet_subset hnot hE] at h3
      exact absurd (mem_evenSet_iff.mp h3) (by decide)
  rw [Set.union_empty_iff, ← Set.disjoint_iff_inter_eq_empty, ← Set.disjoint_iff_inter_eq_empty]
    at hemp
  have hdisjYF : Disjoint (closedOfPFilter F) (closedOfPFilter (complPFilter I)) := by
    rw [Set.disjoint_left]
    intro u huF huI
    have huE : u ∈ evenPrincipalSet := by
      by_contra huEc
      exact Set.disjoint_left.mp hemp.2 huF huEc
    exact Set.disjoint_left.mp hemp.1 huI huE
  obtain ⟨C, hCF, hCI⟩ := (disjoint_closedOfPFilter_complPFilter_iff_exists F I).mp hdisjYF
  have hIeq : I = Order.Ideal.principal C := SetLike.ext fun P ↦
    ⟨fun hPI ↦ Order.Ideal.mem_principal.mpr (hle P hPI C hCF),
      fun hPC ↦ I.lower (Order.Ideal.mem_principal.mp hPC) hCI⟩
  have hFeq : F = Order.PFilter.principal C := SetLike.ext fun Q ↦
    ⟨fun hQF ↦ Order.PFilter.mem_principal.mpr (hle C hCI Q hQF),
      fun hCQ ↦ F.mem_of_le (Order.PFilter.mem_principal.mp hCQ) hCF⟩
  have hIc : complPFilter (Order.Ideal.principal C) = Order.PFilter.principal Cᶜ :=
    SetLike.ext fun b ↦ by
      rw [mem_complPFilter, Order.Ideal.mem_principal, Order.PFilter.mem_principal,
        compl_le_iff_compl_le]
  have hYsub : StoneSpectrum.basicSet C ⊆ evenPrincipalSet := by
    rw [← closedOfPFilter_principal, ← hFeq]
    exact Set.disjoint_compl_right_iff_subset.mp hemp.2
  have hEsub : evenPrincipalSet ⊆ StoneSpectrum.basicSet C := by
    have hEZc : evenPrincipalSet ⊆ (closedOfPFilter (complPFilter I))ᶜ :=
      Set.disjoint_left.mp hemp.1.symm
    rwa [hIeq, hIc, closedOfPFilter_principal, StoneSpectrum.basicSet_compl, compl_compl] at hEZc
  exact evenPrincipalSet_ne_basicSet C (Set.Subset.antisymm hEsub hYsub)

/-- On `NatPowCondAlgebra`, `condiSigma evenPrincipalSet evenPrincipalSet` differs from
`condiPi evenPrincipalSet evenPrincipalSet`. -/
theorem condiSigma_evenPrincipalSet_ne_condiPi :
    ConditionalAlgebra.condiSigma evenPrincipalSet evenPrincipalSet ≠
      ConditionalAlgebra.condiPi evenPrincipalSet evenPrincipalSet := by
  intro heq
  have hmem : natPowPrincipal 3 ∈ ConditionalAlgebra.condiPi evenPrincipalSet evenPrincipalSet := by
    rw [condiPi_natPowCondAlgebra_self]
    trivial
  rw [← heq] at hmem
  exact natPowPrincipal_three_notMem_condiSigma hmem

end NatPowCondAlgebra

namespace ConditionalAlgebra

/-- Non-smoothness of the conditional operator in the variety of conditional algebras: there exists
a conditional algebra `A` and a subset `U` of `StoneSpectrum A` such that
`condiSigma U U ≠ condiPi U U`. -/
theorem exists_condi_not_smooth :
    ∃ (A : Type) (_ : ConditionalAlgebra A) (U : Set (StoneSpectrum A)),
      condiSigma U U ≠ condiPi U U :=
  ⟨NatPowCondAlgebra, inferInstance, NatPowCondAlgebra.evenPrincipalSet,
    NatPowCondAlgebra.condiSigma_evenPrincipalSet_ne_condiPi⟩

/-- There exists a conditional algebra failing `ConditionalAlgebra.IsSmooth`. -/
theorem exists_not_isSmooth : ∃ (A : Type) (_ : ConditionalAlgebra A), ¬ IsSmooth A :=
  ⟨NatPowCondAlgebra, inferInstance, fun h ↦
    NatPowCondAlgebra.condiSigma_evenPrincipalSet_ne_condiPi
      (h NatPowCondAlgebra.evenPrincipalSet NatPowCondAlgebra.evenPrincipalSet)⟩

end ConditionalAlgebra

end Papers.arxiv_2404_13480
