module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On semisubtractive ideals
   of semirings", arXiv:2409.16192 (v1), https://arxiv.org/abs/2409.16192. Original paper
   copyright (c) 2024 Amartya Goswami, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16192.GolanClosure
public import Mathlib.Topology.Sober
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.RingTheory.Congruence.Defs
import PaperLib.Algebra.Semimodule.Boolean
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semisubtractive Spaces and `s`-Congruences

This module formalizes Section 2.5 ("Semisubtractive spaces") and Section 2.6 ("`s`-congruences")
of Amartya Goswami, "On semisubtractive ideals of semirings" (`arXiv:2409.16192v1`), under standard
Lean axioms.

On the set `SemisubtractiveIdeal S` (`ℐ_s(S)` in the source), the subbasic closed sets `hull A`
(`{B | A ≤ B}`) generate the semisubtractive topology `τ_s`. We prove that `SemisubtractiveIdeal S`
is `T₀`, quasi-sober (hence sober), connected, and compact (and that the subspace of proper
semisubtractive ideals is also compact), and we study the induced continuous map
`comapSpace φ := SemisubtractiveIdeal.comap φ` for a semiring homomorphism `φ : S →+* T`.

For `s`-congruences, we formalize the congruence `sRingCon A`
(`x ~_A y ↔ ∃ d ∈ A ∩ 𝒱(S), x = y + d`)
associated to a semisubtractive ideal `A`, the carrier `SCongruence S` (`𝒞_s(S)`), and the maps
`toSCongruence` (`Φ`) and `idealOfSCongruence` (`Ψ`). We exhibit counterexamples to the unguarded
homeomorphism claim of Proposition 2.28(2) and the unguarded bijection claim of Theorem 2.30,
together with their sharp repaired versions.

## Main declarations

- `Papers.arxiv_2409_16192.hull`,
  `Papers.arxiv_2409_16192.instTopologicalSpaceSemisubtractiveIdeal`: the subbasic closed sets
  `ℋ(A)` and the semisubtractive topology `τ_s` on `SemisubtractiveIdeal S`.
- `Papers.arxiv_2409_16192.closure_singleton_eq_hull`,
  `Papers.arxiv_2409_16192.instT0SpaceSemisubtractiveIdeal`,
  `Papers.arxiv_2409_16192.instQuasiSoberSemisubtractiveIdeal`,
  `Papers.arxiv_2409_16192.instConnectedSpaceSemisubtractiveIdeal`,
  `Papers.arxiv_2409_16192.instCompactSpaceSemisubtractiveIdeal`,
  `Papers.arxiv_2409_16192.isCompact_proper_semisubtractiveIdeals`: topological properties of
  semisubtractive spaces.
- `Papers.arxiv_2409_16192.comapSpace`,
  `Papers.arxiv_2409_16192.continuous_comapSpace`,
  `Papers.arxiv_2409_16192.isEmbedding_comapSpace_of_surjective`,
  `Papers.arxiv_2409_16192.homeomorphRangeComapSpace`,
  `Papers.arxiv_2409_16192.exists_surjective_isEmpty_homeomorph_hull_ker`,
  `Papers.arxiv_2409_16192.homeomorphHullKerOfSaturated`,
  `Papers.arxiv_2409_16192.homeomorphHullKerOfAddInvSetEqUniv`,
  `Papers.arxiv_2409_16192.closure_range_comapSpace`,
  `Papers.arxiv_2409_16192.dense_range_comapSpace_iff`: functoriality, embedding/homeomorphism
  analysis, and density of `comapSpace φ`.
- `Papers.arxiv_2409_16192.sCongrRel`, `Papers.arxiv_2409_16192.sRingCon`,
  `Papers.arxiv_2409_16192.IsSCongruence`, `Papers.arxiv_2409_16192.SCongruence`,
  `Papers.arxiv_2409_16192.toSCongruence`, `Papers.arxiv_2409_16192.idealOfSCongruence`:
  `s`-congruences and the correspondence maps `Φ` and `Ψ`.
- `Papers.arxiv_2409_16192.not_injective_toSCongruence_nat`,
  `Papers.arxiv_2409_16192.exists_isEmpty_semisubtractiveIdeal_equiv_sCongruence`,
  `Papers.arxiv_2409_16192.sCongruenceEquivSubAddInv`,
  `Papers.arxiv_2409_16192.bijective_toSCongruence_iff_addInvSet_eq_univ`: counterexamples and
  sharp repaired bijections for `s`-congruences.

## Source correspondence

- Section 2.5 topology definition: `hull`, `hull_def`, `mem_hull`, `hull_bot`, `top_mem_hull`,
  `hull_nonempty`, `hull_iSup`, `instTopologicalSpaceSemisubtractiveIdeal`, `isClosed_hull`.
- Proposition 2.23 & Lemma 2.24: `closure_singleton_eq_hull`,
  `specializes_semisubtractiveIdeal_iff`, `isGenericPoint_hull`, `isIrreducible_hull`,
  `instT0SpaceSemisubtractiveIdeal`.
- Theorem 2.25: `instQuasiSoberSemisubtractiveIdeal`,
  `existsUnique_isGenericPoint_semisubtractiveIdeal`.
- Proposition 2.26: `instConnectedSpaceSemisubtractiveIdeal`.
- Proposition 2.27: `instCompactSpaceSemisubtractiveIdeal`,
  `isCompact_proper_semisubtractiveIdeals`.
- Proposition 2.28: `comapSpace`, `comapSpace_def`, `comapSpace_apply`,
  `preimage_comapSpace_hull`, `continuous_comapSpace`,
  `exists_surjective_isEmpty_homeomorph_hull_ker`, `isEmbedding_comapSpace_of_surjective`,
  `homeomorphRangeComapSpace`, `range_comapSpace_subset_hull_ker`,
  `range_comapSpace_eq_hull_ker_of_saturated`, `homeomorphHullKerOfSaturated`,
  `homeomorphHullKerOfAddInvSetEqUniv`, `closure_range_comapSpace`, `dense_range_comapSpace_iff`.
- Section 2.6 definition & Proposition 2.29: `sCongrRel`, `sCongrRel_def`, `sCongrRel_refl`,
  `sCongrRel_symm`, `sCongrRel_trans`, `sCongrRel_equivalence`, `sCongrRel_add`, `sCongrRel_mul`,
  `sRingCon`, `sRingCon_apply`.
- Theorem 2.30: `IsSCongruence`, `isSCongruence_def`, `SCongruence`, `toSCongruence`,
  `idealOfSCongruence`, `mem_idealOfSCongruence`, `toIdeal_idealOfSCongruence_toSCongruence`,
  `toSCongruence_idealOfSCongruence`, `not_injective_toSCongruence_nat`,
  `exists_isEmpty_semisubtractiveIdeal_equiv_sCongruence`, `sCongruenceEquivSubAddInv`,
  `bijective_toSCongruence_iff_addInvSet_eq_univ`.

## Formalization Notes

Two statements and three proof steps in Sections 2.5–2.6 of `arXiv:2409.16192v1` require correction
or clarification for general commutative semirings:

1. **Theorem 2.25 & Proposition 2.27 proofs (`SSI.tex:557–579`)**: In the proof of Theorem 2.25,
   `⋂_λ ℋ(a_λ)` equals `ℋ(∑_λ a_λ)` (`hull_iSup`) rather than `ℋ(⋂_λ a_λ)` (and line 557 writes
   `c_G(a_λ)` in place of `ℋ(a_λ)`). In Proposition 2.27, `S ∈ ℐ_s(S)` (`⊤`) lies in every
   `hull A` (`top_mem_hull`), so `hull A` is always nonempty; both the full space
   `SemisubtractiveIdeal S` and the proper subspace `{A | A ≠ ⊤}` are compact.
2. **Proposition 2.28(2)**: For a surjective semiring homomorphism `φ : S →+* T`,
   `comapSpace φ` is always a topological embedding (`isEmbedding_comapSpace_of_surjective`), hence
   a homeomorphism onto `Set.range (comapSpace φ)` (`homeomorphRangeComapSpace`), but its range need
   not equal `hull (kerSemisubtractiveIdeal φ)` and `SemisubtractiveIdeal T` need not be
   homeomorphic to `hull (kerSemisubtractiveIdeal φ)`
   (`exists_surjective_isEmpty_homeomorph_hull_ker`).
   Repaired when every `A ∈ hull (kerSemisubtractiveIdeal φ)` has semisubtractive saturated image
   (`homeomorphHullKerOfSaturated`), in particular when `addInvSet S = Set.univ`
   (`homeomorphHullKerOfAddInvSetEqUniv`). (Also, in Proposition 2.28(1) and (3), `(comapSpace φ)⁻¹'
   (hull A)` is `hull (golanClosureSemisubtractive (Ideal.map φ A.toIdeal))` and `closure
   (Set.range (comapSpace φ)) = hull (kerSemisubtractiveIdeal φ)` follows directly because
   `comapSpace φ ⊥ = kerSemisubtractiveIdeal φ` is a generic point.)
3. **Theorem 2.30**: For `A : SemisubtractiveIdeal S`, `idealOfSCongruence (toSCongruence A)` has
   underlying ideal `A.toIdeal ⊓ addInvIdeal S` rather than `A.toIdeal`, so `toSCongruence` fails to
   be injective already on `S = ℕ` (`not_injective_toSCongruence_nat`) and no bijection between
   `SemisubtractiveIdeal S` and `SCongruence S` exists in general
   (`exists_isEmpty_semisubtractiveIdeal_equiv_sCongruence`). Repaired sharply via the bijection
   `{A : SemisubtractiveIdeal S // (A : Set S) ⊆ addInvSet S} ≃ SCongruence S`
   (`sCongruenceEquivSubAddInv`), and `toSCongruence` is bijective if and only if
   `addInvSet S = Set.univ` (`bijective_toSCongruence_iff_addInvSet_eq_univ`).
-/

@[expose] public section

namespace Papers.arxiv_2409_16192

/-! ### Section 2.5: Subbasic closed sets `hull A` and the semisubtractive topology `τ_s` -/

/-- The subbasic closed set `ℋ(A) = {B ∈ ℐ_s(S) | A ≤ B}` associated to a semisubtractive ideal
`A` of a commutative semiring `S`. -/
def hull {S : Type*} [CommSemiring S] (A : SemisubtractiveIdeal S) :
    Set (SemisubtractiveIdeal S) :=
  {B : SemisubtractiveIdeal S | A ≤ B}

/-- Definitional expansion of `hull A`. -/
theorem hull_def {S : Type*} [CommSemiring S] (A : SemisubtractiveIdeal S) :
    hull A = {B : SemisubtractiveIdeal S | A ≤ B} :=
  rfl

/-- A semisubtractive ideal `B` belongs to `hull A` if and only if `A ≤ B`. -/
@[simp]
theorem mem_hull {S : Type*} [CommSemiring S] {A B : SemisubtractiveIdeal S} :
    B ∈ hull A ↔ A ≤ B :=
  Iff.rfl

/-- The hull of the zero semisubtractive ideal `⊥` is the entire space `SemisubtractiveIdeal S`. -/
theorem hull_bot {S : Type*} [CommSemiring S] :
    hull (⊥ : SemisubtractiveIdeal S) = Set.univ :=
  Set.ext fun _ ↦ by simp

/-- The unit semisubtractive ideal `⊤` belongs to `hull A` for every `A`. -/
theorem top_mem_hull {S : Type*} [CommSemiring S] (A : SemisubtractiveIdeal S) :
    (⊤ : SemisubtractiveIdeal S) ∈ hull A :=
  mem_hull.mpr le_top

/-- Every hull `hull A` is nonempty, witnessed by `⊤`. -/
theorem hull_nonempty {S : Type*} [CommSemiring S] (A : SemisubtractiveIdeal S) :
    (hull A).Nonempty :=
  ⟨⊤, top_mem_hull A⟩

/-- The hull of an arbitrary indexed supremum of semisubtractive ideals equals the intersection of
their hulls. -/
theorem hull_iSup {S : Type*} [CommSemiring S] {ι : Sort*}
    (f : ι → SemisubtractiveIdeal S) :
    hull (⨆ i, f i) = ⋂ i, hull (f i) := by
  ext B
  simp [iSup_le_iff]

/-- The sets `hull A` (`A : SemisubtractiveIdeal S`) are not closed under binary unions in general
(`SSI.tex:532`): in `SemisubtractiveIdeal ℕ`, `hull (2ℕ) ∪ hull (3ℕ)` is not of the form `hull C`
for any `C : SemisubtractiveIdeal ℕ`. -/
theorem not_exists_hull_eq_union_nat :
    ∃ A₁ A₂ : SemisubtractiveIdeal ℕ,
      ¬ ∃ C : SemisubtractiveIdeal ℕ, hull A₁ ∪ hull A₂ = hull C := by
  let A₁ : SemisubtractiveIdeal ℕ :=
    ⟨Ideal.span ({2} : Set ℕ),
      isSemisubtractive_of_isSubtractive (isSubtractive_nat_span_singleton 2)⟩
  let A₂ : SemisubtractiveIdeal ℕ :=
    ⟨Ideal.span ({3} : Set ℕ),
      isSemisubtractive_of_isSubtractive (isSubtractive_nat_span_singleton 3)⟩
  refine ⟨A₁, A₂, ?_⟩
  rintro ⟨C, hC⟩
  have hCA₁ : C ≤ A₁ := mem_hull.mp (hC ▸ Or.inl (mem_hull.mpr le_rfl))
  have hCA₂ : C ≤ A₂ := mem_hull.mp (hC ▸ Or.inr (mem_hull.mpr le_rfl))
  have hmem : A₁ ⊓ A₂ ∈ hull A₁ ∪ hull A₂ := hC.symm ▸ mem_hull.mpr (le_inf hCA₁ hCA₂)
  rcases hmem with h1 | h2
  · have h2mem : (2 : ℕ) ∈ A₂.toIdeal :=
      (toIdeal_le_toIdeal.mpr (mem_hull.mp h1) (Ideal.subset_span (Set.mem_singleton 2))).2
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2mem
    omega
  · have h3mem : (3 : ℕ) ∈ A₁.toIdeal :=
      (toIdeal_le_toIdeal.mpr (mem_hull.mp h2) (Ideal.subset_span (Set.mem_singleton 3))).1
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h3mem
    omega

/-- The semisubtractive topology `τ_s` on `SemisubtractiveIdeal S`, generated by taking the
complements `(hull A)ᶜ` as subbasic open sets (equivalently, `{hull A}` as subbasic closed sets). -/
instance instTopologicalSpaceSemisubtractiveIdeal {S : Type*} [CommSemiring S] :
    TopologicalSpace (SemisubtractiveIdeal S) :=
  TopologicalSpace.generateFrom
    {U : Set (SemisubtractiveIdeal S) | ∃ A : SemisubtractiveIdeal S, U = (hull A)ᶜ}

/-- Every `hull A` is closed in the semisubtractive topology on `SemisubtractiveIdeal S`. -/
theorem isClosed_hull {S : Type*} [CommSemiring S] (A : SemisubtractiveIdeal S) :
    IsClosed (hull A) := by
  rw [← isOpen_compl_iff]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨A, rfl⟩

/-! ### Separation, specialization, and irreducibility of `SemisubtractiveIdeal S` -/

/-- The closure of a singleton `{A}` in the semisubtractive topology equals `hull A`. -/
theorem closure_singleton_eq_hull {S : Type*} [CommSemiring S] (A : SemisubtractiveIdeal S) :
    closure ({A} : Set (SemisubtractiveIdeal S)) = hull A := by
  refine subset_antisymm
    (closure_minimal (Set.singleton_subset_iff.mpr (mem_hull.mpr le_rfl)) (isClosed_hull A))
    fun B hB ↦ mem_closure_iff.mpr fun U hU hBU ↦ ?_
  have hAB : A ≤ B := mem_hull.mp hB
  suffices A ∈ U from ⟨A, this, Set.mem_singleton A⟩
  change TopologicalSpace.GenerateOpen
    {V : Set (SemisubtractiveIdeal S) | ∃ C : SemisubtractiveIdeal S, V = (hull C)ᶜ} U at hU
  induction hU with
  | basic _ hs =>
    obtain ⟨C, rfl⟩ := hs
    exact fun hCA ↦ hBU (mem_hull.mpr ((mem_hull.mp hCA).trans hAB))
  | univ => exact Set.mem_univ A
  | inter _ _ _ _ ihs iht => exact ⟨ihs hBU.1, iht hBU.2⟩
  | sUnion _ _ ih =>
    obtain ⟨V, hVS, hBV⟩ := hBU
    exact ⟨V, hVS, ih V hVS hBV⟩

/-- In the semisubtractive topology, `A ⤳ B` holds if and only if `A ≤ B`. -/
theorem specializes_semisubtractiveIdeal_iff {S : Type*} [CommSemiring S]
    {A B : SemisubtractiveIdeal S} :
    (A ⤳ B) ↔ A ≤ B := by
  rw [specializes_iff_mem_closure, closure_singleton_eq_hull, mem_hull]

/-- Every semisubtractive ideal `A` is a generic point of `hull A`. -/
theorem isGenericPoint_hull {S : Type*} [CommSemiring S] (A : SemisubtractiveIdeal S) :
    IsGenericPoint A (hull A) :=
  closure_singleton_eq_hull A

/-- Every subbasic closed set `hull A` is irreducible in the semisubtractive topology. -/
theorem isIrreducible_hull {S : Type*} [CommSemiring S] (A : SemisubtractiveIdeal S) :
    IsIrreducible (hull A) :=
  (isGenericPoint_hull A).isIrreducible

/-- Every semisubtractive space `SemisubtractiveIdeal S` is `T₀`. -/
instance instT0SpaceSemisubtractiveIdeal {S : Type*} [CommSemiring S] :
    T0Space (SemisubtractiveIdeal S) :=
  (t0Space_iff_inseparable _).2 fun _ _ hAB ↦
    le_antisymm
      (specializes_semisubtractiveIdeal_iff.mp hAB.specializes)
      (specializes_semisubtractiveIdeal_iff.mp hAB.symm.specializes)

/-! ### Sobriety, connectedness, and compactness of `SemisubtractiveIdeal S` -/

/-- An irreducible set covered by a finite union of closed sets is contained in one of them. -/
private theorem exists_subset_of_isIrreducible_biUnion_finset {α : Type*} [TopologicalSpace α]
    {D : Set α} (hD : IsIrreducible D) {ι : Type*} (s : Finset ι) (C : ι → Set α)
    (hC : ∀ i ∈ s, IsClosed (C i)) (hsub : D ⊆ ⋃ i ∈ s, C i) :
    ∃ i ∈ s, D ⊆ C i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty] at hsub
    obtain ⟨x, hx⟩ := hD.nonempty
    exact (hsub hx).elim
  | @insert i s his ih =>
    rw [Finset.set_biUnion_insert] at hsub
    by_cases hi : D ⊆ C i
    · exact ⟨i, Finset.mem_insert_self i s, hi⟩
    · by_cases hs : D ⊆ ⋃ j ∈ s, C j
      · obtain ⟨j, hjs, hj⟩ := ih (fun j hjs ↦ hC j (Finset.mem_insert_of_mem hjs)) hs
        exact ⟨j, Finset.mem_insert_of_mem hjs, hj⟩
      · exfalso
        have h1 : (D ∩ (C i)ᶜ).Nonempty := Set.inter_compl_nonempty_iff.mpr hi
        have h2 : (D ∩ (⋃ j ∈ s, C j)ᶜ).Nonempty := Set.inter_compl_nonempty_iff.mpr hs
        have ho1 : IsOpen (C i)ᶜ := (hC i (Finset.mem_insert_self i s)).isOpen_compl
        have ho2 : IsOpen (⋃ j ∈ s, C j)ᶜ :=
          (isClosed_biUnion_finset fun j hjs ↦ hC j (Finset.mem_insert_of_mem hjs)).isOpen_compl
        obtain ⟨x, hxD, hxi, hxs⟩ := hD.isPreirreducible _ _ ho1 ho2 h1 h2
        rcases hsub hxD with h | h
        · exact hxi h
        · exact hxs h

/-- Every semisubtractive space `SemisubtractiveIdeal S` is quasi-sober (and hence sober, since it
is `T₀`). -/
instance instQuasiSoberSemisubtractiveIdeal {S : Type*} [CommSemiring S] :
    QuasiSober (SemisubtractiveIdeal S) where
  sober {D} hD hclosed := by
    classical
    let A₀ : SemisubtractiveIdeal S := sSup {A : SemisubtractiveIdeal S | D ⊆ hull A}
    have hD_sub : D ⊆ hull A₀ := fun B hB ↦ mem_hull.mpr (sSup_le fun A hDA ↦ mem_hull.mp (hDA hB))
    have hA₀_mem : A₀ ∈ D := by
      by_contra hA₀D
      have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis
        (rfl : (inferInstance : TopologicalSpace (SemisubtractiveIdeal S)) =
          TopologicalSpace.generateFrom
            {U : Set (SemisubtractiveIdeal S) | ∃ A : SemisubtractiveIdeal S, U = (hull A)ᶜ})
      obtain ⟨_, ⟨F, ⟨hF_fin, hF_sub⟩, rfl⟩, hA₀F, hFD⟩ :=
        hbasis.isOpen_iff.mp hclosed.isOpen_compl A₀ hA₀D
      let G : Finset (Set (SemisubtractiveIdeal S)) := hF_fin.toFinset
      have hD_union : D ⊆ ⋃ U ∈ G, Uᶜ := by
        intro x hxD
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not,
          hF_fin.mem_toFinset, G] at hnot
        exact hFD hnot hxD
      have hG_closed : ∀ U ∈ G, IsClosed Uᶜ := fun U hU ↦ by
        obtain ⟨A, rfl⟩ := hF_sub (hF_fin.mem_toFinset.mp hU)
        rw [compl_compl]
        exact isClosed_hull A
      obtain ⟨U, hUG, hDU⟩ := exists_subset_of_isIrreducible_biUnion_finset hD G (·ᶜ) hG_closed
        hD_union
      have hUF : U ∈ F := hF_fin.mem_toFinset.mp hUG
      obtain ⟨A, rfl⟩ := hF_sub hUF
      rw [compl_compl] at hDU
      have hle : A ≤ A₀ := le_sSup hDU
      exact hA₀F _ hUF (mem_hull.mpr hle)
    refine ⟨A₀, ?_⟩
    rw [IsGenericPoint, closure_singleton_eq_hull]
    refine subset_antisymm ?_ hD_sub
    rw [← closure_singleton_eq_hull]
    exact closure_minimal (Set.singleton_subset_iff.mpr hA₀_mem) hclosed

/-- Every nonempty irreducible closed subset of `SemisubtractiveIdeal S` has a unique generic
point. -/
theorem existsUnique_isGenericPoint_semisubtractiveIdeal {S : Type*} [CommSemiring S]
    {D : Set (SemisubtractiveIdeal S)} (hD : IsIrreducible D) (hclosed : IsClosed D) :
    ∃! A : SemisubtractiveIdeal S, IsGenericPoint A D := by
  obtain ⟨A, hA⟩ := QuasiSober.sober hD hclosed
  exact ⟨A, hA, fun B hB ↦ hB.eq hA⟩

/-- Every semisubtractive space `SemisubtractiveIdeal S` is connected. -/
instance instConnectedSpaceSemisubtractiveIdeal {S : Type*} [CommSemiring S] :
    ConnectedSpace (SemisubtractiveIdeal S) where
  isPreconnected_univ := by
    rw [← hull_bot]
    exact (isIrreducible_hull (⊥ : SemisubtractiveIdeal S)).isPreirreducible.isPreconnected
  toNonempty := ⟨⊥⟩

/-- Any open subset of `SemisubtractiveIdeal S` containing `⊤` must be `Set.univ`. -/
private theorem eq_univ_of_isOpen_of_top_mem {S : Type*} [CommSemiring S]
    {U : Set (SemisubtractiveIdeal S)} (hU : IsOpen U) (htop : (⊤ : SemisubtractiveIdeal S) ∈ U) :
    U = Set.univ := by
  change TopologicalSpace.GenerateOpen
    {V : Set (SemisubtractiveIdeal S) | ∃ A : SemisubtractiveIdeal S, V = (hull A)ᶜ} U at hU
  induction hU with
  | basic _ hs =>
    obtain ⟨A, rfl⟩ := hs
    exact (htop (top_mem_hull A)).elim
  | univ => rfl
  | inter _ _ _ _ ihs iht =>
    rw [ihs htop.1, iht htop.2, Set.inter_univ]
  | sUnion _ _ ih =>
    obtain ⟨V, hVS, htopV⟩ := htop
    exact Set.eq_univ_of_subset (Set.subset_sUnion_of_mem hVS) (ih V hVS htopV)

/-- Every semisubtractive space `SemisubtractiveIdeal S` is compact (quasi-compact). -/
instance instCompactSpaceSemisubtractiveIdeal {S : Type*} [CommSemiring S] :
    CompactSpace (SemisubtractiveIdeal S) where
  isCompact_univ := isCompact_iff_finite_subcover.mpr fun U hUo hcover ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ (⊤ : SemisubtractiveIdeal S)))
    refine ⟨{i}, fun x _ ↦ ?_⟩
    rw [Finset.set_biUnion_singleton, eq_univ_of_isOpen_of_top_mem (hUo i) hi]
    trivial

/-- The subspace `{A : SemisubtractiveIdeal S | A ≠ ⊤}` of proper semisubtractive ideals is compact
in the semisubtractive topology. -/
theorem isCompact_proper_semisubtractiveIdeals {S : Type*} [CommSemiring S] :
    IsCompact {A : SemisubtractiveIdeal S | A ≠ ⊤} := by
  classical
  refine isCompact_generateFrom (rfl : (inferInstance : TopologicalSpace (SemisubtractiveIdeal S)) =
    TopologicalSpace.generateFrom
      {U : Set (SemisubtractiveIdeal S) | ∃ A : SemisubtractiveIdeal S, U = (hull A)ᶜ})
    fun P hP hcover ↦ ?_
  choose f hf using fun U : P ↦ hP U.2
  have hsup_top : (⨆ U : P, f U) = ⊤ := by
    by_contra hne
    obtain ⟨U, hUP, hmem⟩ := Set.mem_sUnion.mp (hcover hne)
    have hUeq : U = (hull (f ⟨U, hUP⟩))ᶜ := hf ⟨U, hUP⟩
    rw [hUeq] at hmem
    exact hmem (mem_hull.mpr (le_iSup f ⟨U, hUP⟩))
  have h1 : (1 : S) ∈ ⨆ U : P, (f U).toIdeal := by
    rw [← toIdeal_iSup, hsup_top, toIdeal_top]
    exact Submodule.mem_top
  obtain ⟨G, hG⟩ := Submodule.iSup_induction (fun U : P ↦ (f U).toIdeal)
    (motive := fun x : S ↦ ∃ G : Finset P, x ∈ ⨆ U ∈ G, (f U).toIdeal) h1
    (fun U x hx ↦ ⟨{U}, by
      rw [iSup_subtype']
      exact Submodule.mem_iSup_of_mem ⟨U, Finset.mem_singleton_self U⟩ hx⟩)
    ⟨∅, Submodule.zero_mem _⟩
    (fun x y ⟨G₁, hx⟩ ⟨G₂, hy⟩ ↦ ⟨G₁ ∪ G₂, Submodule.add_mem _
      ((biSup_mono fun _ hU ↦ Finset.mem_union_left G₂ hU :
        (⨆ U ∈ G₁, (f U).toIdeal) ≤ ⨆ U ∈ G₁ ∪ G₂, (f U).toIdeal) hx)
      ((biSup_mono fun _ hU ↦ Finset.mem_union_right G₁ hU :
        (⨆ U ∈ G₂, (f U).toIdeal) ≤ ⨆ U ∈ G₁ ∪ G₂, (f U).toIdeal) hy)⟩)
  refine ⟨Subtype.val '' (G : Set P), ?_, (G.finite_toSet.image Subtype.val), ?_⟩
  · rintro _ ⟨U, _, rfl⟩
    exact U.2
  · intro B hB
    by_contra hnot
    have hle : ∀ U ∈ G, f U ≤ B := fun U hUG ↦ by
      by_contra hnotle
      apply hnot
      refine Set.mem_sUnion_of_mem ?_ ⟨U, hUG, rfl⟩
      have hUeq : (U : Set (SemisubtractiveIdeal S)) = (hull (f U))ᶜ := hf U
      rw [hUeq]
      exact fun hmem ↦ hnotle (mem_hull.mp hmem)
    have hB_ideal : (⨆ U ∈ G, (f U).toIdeal) ≤ B.toIdeal :=
      iSup₂_le fun U hUG ↦ toIdeal_le_toIdeal.mpr (hle U hUG)
    exact hB (SemisubtractiveIdeal.ext (by
      rw [toIdeal_top, Ideal.eq_top_iff_one]
      exact hB_ideal hG))

/-! ### Continuous maps `comapSpace φ` between semisubtractive spaces -/

/-- The map `SemisubtractiveIdeal T → SemisubtractiveIdeal S` induced by a semiring homomorphism
`φ : S →+* T` via contraction (`B ↦ φ⁻¹(B)`). -/
def comapSpace {S T : Type*} [CommSemiring S] [CommSemiring T] (φ : S →+* T) :
    SemisubtractiveIdeal T → SemisubtractiveIdeal S :=
  SemisubtractiveIdeal.comap φ

/-- Definitional expansion of `comapSpace φ`. -/
theorem comapSpace_def {S T : Type*} [CommSemiring S] [CommSemiring T] (φ : S →+* T) :
    comapSpace φ = SemisubtractiveIdeal.comap φ :=
  rfl

/-- Evaluation of `comapSpace φ` on a semisubtractive ideal `B`. -/
@[simp]
theorem comapSpace_apply {S T : Type*} [CommSemiring S] [CommSemiring T]
    (φ : S →+* T) (B : SemisubtractiveIdeal T) :
    comapSpace φ B = SemisubtractiveIdeal.comap φ B :=
  rfl

/-- The preimage of a subbasic closed set `hull A` under `comapSpace φ` is the subbasic closed set
`hull (golanClosureSemisubtractive (Ideal.map φ A.toIdeal))`. -/
theorem preimage_comapSpace_hull {S T : Type*} [CommSemiring S] [CommSemiring T]
    (φ : S →+* T) (A : SemisubtractiveIdeal S) :
    (comapSpace φ) ⁻¹' (hull A) =
      hull (golanClosureSemisubtractive (Ideal.map φ A.toIdeal)) := by
  ext B
  simp only [Set.mem_preimage, mem_hull, comapSpace_apply, ← toIdeal_le_toIdeal,
    toIdeal_comap, toIdeal_golanClosureSemisubtractive]
  exact ⟨fun h ↦ golanClosure_minimal (Ideal.map_le_iff_le_comap.mpr h) B.isSemisubtractive,
    fun h ↦ Ideal.map_le_iff_le_comap.mp ((le_golanClosure _).trans h)⟩

/-- For every semiring homomorphism `φ : S →+* T`, the induced contraction map
`comapSpace φ : SemisubtractiveIdeal T → SemisubtractiveIdeal S` is continuous. -/
theorem continuous_comapSpace {S T : Type*} [CommSemiring S] [CommSemiring T] (φ : S →+* T) :
    Continuous (comapSpace φ) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨A, rfl⟩
  rw [Set.preimage_compl, preimage_comapSpace_hull]
  exact (isClosed_hull _).isOpen_compl

/-! #### Counterexample to Proposition 2.28(2) -/

/-- The subsemiring `ℚ≥0[z]/(z²)` represented by `(c0, d) ∈ ℚ × ℚ` with `0 ≤ c0`. -/
private structure RatDual where
  c0 : ℚ
  d : ℚ
  hc0 : 0 ≤ c0

@[ext]
private theorem RatDual.ext {x y : RatDual} (h0 : x.c0 = y.c0) (hd : x.d = y.d) : x = y := by
  cases x
  cases y
  simp only at h0 hd
  subst h0
  subst hd
  rfl

private instance : Zero RatDual := ⟨⟨0, 0, le_rfl⟩⟩
private instance : One RatDual := ⟨⟨1, 0, zero_le_one⟩⟩
private instance : Add RatDual := ⟨fun x y ↦ ⟨x.c0 + y.c0, x.d + y.d, add_nonneg x.hc0 y.hc0⟩⟩
private instance : Mul RatDual :=
  ⟨fun x y ↦ ⟨x.c0 * y.c0, x.c0 * y.d + x.d * y.c0, mul_nonneg x.hc0 y.hc0⟩⟩

@[simp] private theorem rd_zero_c0 : (0 : RatDual).c0 = 0 := rfl
@[simp] private theorem rd_zero_d : (0 : RatDual).d = 0 := rfl
@[simp] private theorem rd_one_c0 : (1 : RatDual).c0 = 1 := rfl
@[simp] private theorem rd_one_d : (1 : RatDual).d = 0 := rfl
@[simp] private theorem rd_add_c0 (x y : RatDual) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] private theorem rd_add_d (x y : RatDual) : (x + y).d = x.d + y.d := rfl
@[simp] private theorem rd_mul_c0 (x y : RatDual) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] private theorem rd_mul_d (x y : RatDual) :
    (x * y).d = x.c0 * y.d + x.d * y.c0 := rfl

private instance : CommSemiring RatDual where
  nsmul := nsmulRec
  npow := npowRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

private instance : Nontrivial RatDual :=
  ⟨⟨0, 1, fun h ↦ by have h0 := congrArg RatDual.c0 h; norm_num at h0⟩⟩

/-- The subsemiring `ℚ≥0[u, v]/(u², u v, v²)` represented by `(c0, a, b) ∈ ℚ³` with
`0 ≤ c0, a, b`. -/
private structure RatTriple where
  c0 : ℚ
  a : ℚ
  b : ℚ
  hc0 : 0 ≤ c0
  ha : 0 ≤ a
  hb : 0 ≤ b

@[ext]
private theorem RatTriple.ext {x y : RatTriple} (h0 : x.c0 = y.c0) (ha : x.a = y.a)
    (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  simp only at h0 ha hb
  subst h0
  subst ha
  subst hb
  rfl

private instance : Zero RatTriple := ⟨⟨0, 0, 0, le_rfl, le_rfl, le_rfl⟩⟩
private instance : One RatTriple := ⟨⟨1, 0, 0, zero_le_one, le_rfl, le_rfl⟩⟩
private instance : Add RatTriple :=
  ⟨fun x y ↦ ⟨x.c0 + y.c0, x.a + y.a, x.b + y.b,
    add_nonneg x.hc0 y.hc0, add_nonneg x.ha y.ha, add_nonneg x.hb y.hb⟩⟩
private instance : Mul RatTriple :=
  ⟨fun x y ↦ ⟨x.c0 * y.c0, x.c0 * y.a + x.a * y.c0, x.c0 * y.b + x.b * y.c0,
    mul_nonneg x.hc0 y.hc0,
    add_nonneg (mul_nonneg x.hc0 y.ha) (mul_nonneg x.ha y.hc0),
    add_nonneg (mul_nonneg x.hc0 y.hb) (mul_nonneg x.hb y.hc0)⟩⟩

@[simp] private theorem rt_zero_c0 : (0 : RatTriple).c0 = 0 := rfl
@[simp] private theorem rt_zero_a : (0 : RatTriple).a = 0 := rfl
@[simp] private theorem rt_zero_b : (0 : RatTriple).b = 0 := rfl
@[simp] private theorem rt_one_c0 : (1 : RatTriple).c0 = 1 := rfl
@[simp] private theorem rt_one_a : (1 : RatTriple).a = 0 := rfl
@[simp] private theorem rt_one_b : (1 : RatTriple).b = 0 := rfl
@[simp] private theorem rt_add_c0 (x y : RatTriple) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] private theorem rt_add_a (x y : RatTriple) : (x + y).a = x.a + y.a := rfl
@[simp] private theorem rt_add_b (x y : RatTriple) : (x + y).b = x.b + y.b := rfl
@[simp] private theorem rt_mul_c0 (x y : RatTriple) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] private theorem rt_mul_a (x y : RatTriple) :
    (x * y).a = x.c0 * y.a + x.a * y.c0 := rfl
@[simp] private theorem rt_mul_b (x y : RatTriple) :
    (x * y).b = x.c0 * y.b + x.b * y.c0 := rfl

private instance : CommSemiring RatTriple where
  nsmul := nsmulRec
  npow := npowRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

private instance : Nontrivial RatTriple :=
  ⟨⟨0, 1, fun h ↦ by have h0 := congrArg RatTriple.c0 h; norm_num at h0⟩⟩

/-- The nilpotent semisubtractive ideal `{(0, d) | d ∈ ℚ}` of `RatDual`. -/
private def ratDualNilIdeal : SemisubtractiveIdeal RatDual :=
  ⟨{ carrier := {x : RatDual | x.c0 = 0}
     zero_mem' := rfl
     add_mem' := fun {x y} hx hy ↦ by
       change x.c0 + y.c0 = 0
       change x.c0 = 0 at hx
       change y.c0 = 0 at hy
       linarith
     smul_mem' := fun r x hx ↦ by
       change r.c0 * x.c0 = 0
       change x.c0 = 0 at hx
       simp [hx] },
   fun x y hxy _ ↦ by
     have hc0 : x.c0 + y.c0 = 0 := congrArg RatDual.c0 hxy
     change y.c0 = 0
     linarith [x.hc0, y.hc0]⟩

/-- Every semisubtractive ideal of `RatDual` is one of `⊥`, `ratDualNilIdeal`, or `⊤`. -/
private theorem ratDual_semisubtractiveIdeal_trichotomy (B : SemisubtractiveIdeal RatDual) :
    B = ⊥ ∨ B = ratDualNilIdeal ∨ B = ⊤ := by
  by_cases hc0 : ∃ x ∈ B, x.c0 ≠ 0
  · refine Or.inr (Or.inr ?_)
    obtain ⟨x, hxB, hxc0⟩ := hc0
    let r : RatDual := ⟨x.c0⁻¹, 0, inv_nonneg.mpr x.hc0⟩
    let s : RatDual := ⟨1, -(x.c0⁻¹ * x.d), zero_le_one⟩
    have h1 : s * (r * x) = 1 := by
      ext
      · change 1 * (x.c0⁻¹ * x.c0) = 1
        rw [one_mul, inv_mul_cancel₀ hxc0]
      · change 1 * (x.c0⁻¹ * x.d + 0 * x.c0) + -(x.c0⁻¹ * x.d) * (x.c0⁻¹ * x.c0) = 0
        rw [inv_mul_cancel₀ hxc0, zero_mul, add_zero, one_mul, mul_one, add_neg_cancel]
    have h1B : (1 : RatDual) ∈ B.toIdeal := by
      rw [← h1]
      exact B.toIdeal.mul_mem_left s (B.toIdeal.mul_mem_left r hxB)
    exact SemisubtractiveIdeal.ext (by rw [toIdeal_top, Ideal.eq_top_iff_one]; exact h1B)
  · push Not at hc0
    by_cases hd : ∃ x ∈ B, x.d ≠ 0
    · refine Or.inr (Or.inl (SemisubtractiveIdeal.ext (le_antisymm ?_ ?_)))
      · intro x hxB
        exact hc0 x hxB
      · obtain ⟨x₀, hx₀B, hx₀d⟩ := hd
        have hx₀c0 : x₀.c0 = 0 := hc0 x₀ hx₀B
        let y₀ : RatDual := ⟨0, -x₀.d, le_rfl⟩
        have hy₀_sum : x₀ + y₀ = 0 := by
          ext
          · simp [hx₀c0, y₀]
          · simp [y₀]
        have hy₀B : y₀ ∈ B.toIdeal := B.isSemisubtractive hy₀_sum hx₀B
        intro z hz
        change z.c0 = 0 at hz
        by_cases hpos : 0 ≤ z.d / x₀.d
        · let r : RatDual := ⟨z.d / x₀.d, 0, hpos⟩
          have hrz : r * x₀ = z := by
            ext
            · simp [r, hx₀c0, hz]
            · simp [r, hx₀c0, div_mul_cancel₀ _ hx₀d]
          rw [← hrz]
          exact B.toIdeal.mul_mem_left r hx₀B
        · have hneg : 0 ≤ z.d / (-x₀.d) := by
            have h1 : z.d / x₀.d < 0 := lt_of_not_ge hpos
            have h2 : z.d / (-x₀.d) = -(z.d / x₀.d) := by ring
            linarith
          let r : RatDual := ⟨z.d / (-x₀.d), 0, hneg⟩
          have hrz : r * y₀ = z := by
            ext
            · simp [r, y₀, hz]
            · simp [r, y₀, div_mul_cancel₀ _ (neg_ne_zero.mpr hx₀d)]
          rw [← hrz]
          exact B.toIdeal.mul_mem_left r hy₀B
    · push Not at hd
      refine Or.inl (SemisubtractiveIdeal.ext (le_antisymm ?_ bot_le))
      intro x hxB
      rw [toIdeal_bot, Submodule.mem_bot]
      exact RatDual.ext (hc0 x hxB) (hd x hxB)

/-- Counterexample showing that for a surjective semiring homomorphism `φ : S →+* T`, the space
`SemisubtractiveIdeal T` need not be homeomorphic to `hull (kerSemisubtractiveIdeal φ)`. -/
theorem exists_surjective_isEmpty_homeomorph_hull_ker :
    ∃ (S T : Type) (_ : CommSemiring S) (_ : Nontrivial S)
      (_ : CommSemiring T) (_ : Nontrivial T) (φ : S →+* T),
      Function.Surjective φ ∧
        IsEmpty (SemisubtractiveIdeal T ≃ₜ hull (kerSemisubtractiveIdeal φ)) := by
  classical
  let φ : RatTriple →+* RatDual :=
    { toFun := fun x ↦ ⟨x.c0, x.a - x.b, x.hc0⟩
      map_one' := by ext <;> simp
      map_mul' := fun _ _ ↦ by ext <;> simp; ring
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp; ring }
  have hsurj : Function.Surjective φ := fun y ↦
    ⟨⟨y.c0, max y.d 0, max (-y.d) 0, y.hc0, le_max_right _ _, le_max_right _ _⟩, by
      ext
      · rfl
      · change max y.d 0 - max (-y.d) 0 = y.d
        by_cases h : 0 ≤ y.d
        · have hneg : -y.d ≤ 0 := neg_nonpos.mpr h
          rw [max_eq_left h, max_eq_right hneg, sub_zero]
        · have hle : y.d ≤ 0 := le_of_not_ge h
          have hpos : 0 ≤ -y.d := neg_nonneg.mpr hle
          rw [max_eq_right hle, max_eq_left hpos, zero_sub, neg_neg]⟩
  have hVrt : addInvSet RatTriple = {0} := by
    ext x
    rw [mem_addInvSet, Set.mem_singleton_iff]
    refine ⟨fun ⟨y, hxy⟩ ↦ RatTriple.ext ?_ ?_ ?_, fun h ↦ ⟨0, h.symm ▸ add_zero 0⟩⟩
    · have hc0 : x.c0 + y.c0 = 0 := congrArg RatTriple.c0 hxy
      change x.c0 = 0
      linarith [x.hc0, y.hc0]
    · have ha : x.a + y.a = 0 := congrArg RatTriple.a hxy
      change x.a = 0
      linarith [x.ha, y.ha]
    · have hb : x.b + y.b = 0 := congrArg RatTriple.b hxy
      change x.b = 0
      linarith [x.hb, y.hb]
  let K₀ : SemisubtractiveIdeal RatTriple := kerSemisubtractiveIdeal φ
  let K₁ : SemisubtractiveIdeal RatTriple :=
    ⟨{ carrier := {x : RatTriple | x.c0 = 0 ∧ x.b ≤ x.a}
       zero_mem' := ⟨rfl, le_rfl⟩
       add_mem' := fun {x y} ⟨hx0, hxle⟩ ⟨hy0, hyle⟩ ↦
         ⟨by change x.c0 + y.c0 = 0; linarith,
          by change x.b + y.b ≤ x.a + y.a; linarith⟩
       smul_mem' := fun r x ⟨hx0, hxle⟩ ↦
         ⟨by change r.c0 * x.c0 = 0; simp [hx0], by
           change r.c0 * x.b + r.b * x.c0 ≤ r.c0 * x.a + r.a * x.c0
           rw [hx0, mul_zero, add_zero, mul_zero, add_zero]
           exact mul_le_mul_of_nonneg_left hxle r.hc0⟩ },
     isSemisubtractive_of_addInvSet_eq_zero hVrt _⟩
  let K₂ : SemisubtractiveIdeal RatTriple :=
    ⟨{ carrier := {x : RatTriple | x.c0 = 0 ∧ x.a ≤ x.b}
       zero_mem' := ⟨rfl, le_rfl⟩
       add_mem' := fun {x y} ⟨hx0, hxle⟩ ⟨hy0, hyle⟩ ↦
         ⟨by change x.c0 + y.c0 = 0; linarith,
          by change x.a + y.a ≤ x.b + y.b; linarith⟩
       smul_mem' := fun r x ⟨hx0, hxle⟩ ↦
         ⟨by change r.c0 * x.c0 = 0; simp [hx0], by
           change r.c0 * x.a + r.a * x.c0 ≤ r.c0 * x.b + r.b * x.c0
           rw [hx0, mul_zero, add_zero, mul_zero, add_zero]
           exact mul_le_mul_of_nonneg_left hxle r.hc0⟩ },
     isSemisubtractive_of_addInvSet_eq_zero hVrt _⟩
  let K₃ : SemisubtractiveIdeal RatTriple := ⊤
  have hK₀ : K₀ ∈ hull (kerSemisubtractiveIdeal φ) := mem_hull.mpr le_rfl
  have hK₁ : K₁ ∈ hull (kerSemisubtractiveIdeal φ) := mem_hull.mpr fun x hx ↦ by
    rw [← mem_toIdeal, toIdeal_kerSemisubtractiveIdeal, RingHom.mem_ker] at hx
    have hc0 : x.c0 = 0 := congrArg RatDual.c0 hx
    have hd : x.a - x.b = 0 := congrArg RatDual.d hx
    exact ⟨hc0, by linarith⟩
  have hK₂ : K₂ ∈ hull (kerSemisubtractiveIdeal φ) := mem_hull.mpr fun x hx ↦ by
    rw [← mem_toIdeal, toIdeal_kerSemisubtractiveIdeal, RingHom.mem_ker] at hx
    have hc0 : x.c0 = 0 := congrArg RatDual.c0 hx
    have hd : x.a - x.b = 0 := congrArg RatDual.d hx
    exact ⟨hc0, by linarith⟩
  have hK₃ : K₃ ∈ hull (kerSemisubtractiveIdeal φ) := top_mem_hull _
  let u : RatTriple := ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl⟩
  let v : RatTriple := ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one⟩
  have hu0 : u ∉ K₀ := by
    intro h
    rw [← mem_toIdeal, toIdeal_kerSemisubtractiveIdeal, RingHom.mem_ker] at h
    have hd : (1 : ℚ) - 0 = 0 := congrArg RatDual.d h
    norm_num at hd
  have hv0 : v ∉ K₀ := by
    intro h
    rw [← mem_toIdeal, toIdeal_kerSemisubtractiveIdeal, RingHom.mem_ker] at h
    have hd : (0 : ℚ) - 1 = 0 := congrArg RatDual.d h
    norm_num at hd
  have hu1 : u ∈ K₁ := ⟨rfl, zero_le_one⟩
  have hv1 : v ∉ K₁ := fun h ↦ by
    have hle : (1 : ℚ) ≤ 0 := h.2
    norm_num at hle
  have hu2 : u ∉ K₂ := fun h ↦ by
    have hle : (1 : ℚ) ≤ 0 := h.2
    norm_num at hle
  have hv2 : v ∈ K₂ := ⟨rfl, zero_le_one⟩
  have h1_0 : (1 : RatTriple) ∉ K₀ := fun h ↦ by
    rw [← mem_toIdeal, toIdeal_kerSemisubtractiveIdeal, RingHom.mem_ker] at h
    have hc0 : (1 : ℚ) = 0 := congrArg RatDual.c0 h
    norm_num at hc0
  have h1_1 : (1 : RatTriple) ∉ K₁ := fun h ↦ by
    have hc0 : (1 : ℚ) = 0 := h.1
    norm_num at hc0
  have h1_2 : (1 : RatTriple) ∉ K₂ := fun h ↦ by
    have hc0 : (1 : ℚ) = 0 := h.1
    norm_num at hc0
  have h1_3 : (1 : RatTriple) ∈ K₃ := trivial
  let f : Fin 4 → hull (kerSemisubtractiveIdeal φ) := fun i ↦
    match i with
    | ⟨0, _⟩ => ⟨K₀, hK₀⟩
    | ⟨1, _⟩ => ⟨K₁, hK₁⟩
    | ⟨2, _⟩ => ⟨K₂, hK₂⟩
    | ⟨3, _⟩ => ⟨K₃, hK₃⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hval : (f ⟨i, hi⟩).1 = (f ⟨j, hj⟩).1 := congrArg Subtype.val hij
    interval_cases i <;> interval_cases j <;> simp only [f] at hval
    · rfl
    · exact (hu0 (hval ▸ hu1)).elim
    · exact (hv0 (hval ▸ hv2)).elim
    · exact (h1_0 (hval ▸ h1_3)).elim
    · exact (hu0 (hval.symm ▸ hu1)).elim
    · rfl
    · exact (hu2 (hval ▸ hu1)).elim
    · exact (h1_1 (hval ▸ h1_3)).elim
    · exact (hv0 (hval.symm ▸ hv2)).elim
    · exact (hu2 (hval.symm ▸ hu1)).elim
    · rfl
    · exact (h1_2 (hval ▸ h1_3)).elim
    · exact (h1_0 (hval.symm ▸ h1_3)).elim
    · exact (h1_1 (hval.symm ▸ h1_3)).elim
    · exact (h1_2 (hval.symm ▸ h1_3)).elim
    · rfl
  refine ⟨RatTriple, RatDual, inferInstance, inferInstance, inferInstance, inferInstance,
    φ, hsurj, ⟨fun e ↦ ?_⟩⟩
  let g : Fin 4 → SemisubtractiveIdeal RatDual := e.symm ∘ f
  have hg_inj : Function.Injective g := e.symm.injective.comp hf_inj
  let dualSet : Finset (SemisubtractiveIdeal RatDual) := {⊥, ratDualNilIdeal, ⊤}
  have hsub : Finset.univ.image g ⊆ dualSet := by
    intro B _
    rcases ratDual_semisubtractiveIdeal_trichotomy B with rfl | rfl | rfl <;> simp [dualSet]
  have hcard : 4 ≤ dualSet.card := by
    calc
      4 = (Finset.univ : Finset (Fin 4)).card := by simp
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ dualSet.card := Finset.card_le_card hsub
  have hle3 : dualSet.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  omega

/-! #### Sharp repairs of Proposition 2.28(2) -/

/-- When `φ : S →+* T` is surjective, `comapSpace φ` is injective. -/
theorem injective_comapSpace_of_surjective {S T : Type*} [CommSemiring S] [CommSemiring T]
    {φ : S →+* T} (hφ : Function.Surjective φ) :
    Function.Injective (comapSpace φ) := by
  intro B₁ B₂ hB
  apply SemisubtractiveIdeal.ext
  ext y
  obtain ⟨x, rfl⟩ := hφ y
  have hx := congrArg (fun A : SemisubtractiveIdeal S ↦ x ∈ A) hB
  simpa using hx

/-- When `φ : S →+* T` is surjective, `(comapSpace φ)⁻¹' (hull (comapSpace φ B₀)) = hull B₀`. -/
theorem preimage_comapSpace_hull_comapSpace {S T : Type*} [CommSemiring S] [CommSemiring T]
    {φ : S →+* T} (hφ : Function.Surjective φ) (B₀ : SemisubtractiveIdeal T) :
    (comapSpace φ) ⁻¹' (hull (comapSpace φ B₀)) = hull B₀ := by
  ext B
  simp only [Set.mem_preimage, mem_hull, comapSpace_apply, ← toIdeal_le_toIdeal, toIdeal_comap]
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ h hx⟩
  obtain ⟨x, rfl⟩ := hφ y
  exact h hy

/-- For every surjective semiring homomorphism `φ : S →+* T`, the contraction map
`comapSpace φ : SemisubtractiveIdeal T → SemisubtractiveIdeal S` is a topological embedding. -/
theorem isEmbedding_comapSpace_of_surjective {S T : Type*} [CommSemiring S] [CommSemiring T]
    {φ : S →+* T} (hφ : Function.Surjective φ) :
    Topology.IsEmbedding (comapSpace φ) := by
  refine ⟨⟨le_antisymm (continuous_comapSpace φ).le_induced ?_⟩,
    injective_comapSpace_of_surjective hφ⟩
  refine le_generateFrom ?_
  rintro U ⟨B₀, rfl⟩
  rw [← preimage_comapSpace_hull_comapSpace hφ B₀, ← Set.preimage_compl]
  exact isOpen_induced (isClosed_hull (comapSpace φ B₀)).isOpen_compl

/-- For every surjective semiring homomorphism `φ : S →+* T`, `SemisubtractiveIdeal T` is
homeomorphic to the subspace `Set.range (comapSpace φ)` of `SemisubtractiveIdeal S`. -/
noncomputable def homeomorphRangeComapSpace {S T : Type*} [CommSemiring S] [CommSemiring T]
    {φ : S →+* T} (hφ : Function.Surjective φ) :
    SemisubtractiveIdeal T ≃ₜ Set.range (comapSpace φ) :=
  (isEmbedding_comapSpace_of_surjective hφ).toHomeomorph

/-- Applying `homeomorphRangeComapSpace hφ` yields `comapSpace φ B` in `SemisubtractiveIdeal S`. -/
@[simp]
theorem coe_homeomorphRangeComapSpace_apply {S T : Type*} [CommSemiring S] [CommSemiring T]
    {φ : S →+* T} (hφ : Function.Surjective φ) (B : SemisubtractiveIdeal T) :
    (homeomorphRangeComapSpace hφ B : SemisubtractiveIdeal S) = comapSpace φ B :=
  rfl

/-- The range of `comapSpace φ` is always contained in `hull (kerSemisubtractiveIdeal φ)`. -/
theorem range_comapSpace_subset_hull_ker {S T : Type*} [CommSemiring S] [CommSemiring T]
    (φ : S →+* T) :
    Set.range (comapSpace φ) ⊆ hull (kerSemisubtractiveIdeal φ) := by
  rintro _ ⟨B, rfl⟩
  rw [mem_hull, ← toIdeal_le_toIdeal, toIdeal_kerSemisubtractiveIdeal, comapSpace_apply,
    toIdeal_comap, RingHom.ker_eq_comap_bot]
  exact Ideal.comap_mono bot_le

/-- If every `A ∈ hull (kerSemisubtractiveIdeal φ)` has semisubtractive image
`Ideal.map φ A.toIdeal` and satisfies `Ideal.comap φ (Ideal.map φ A.toIdeal) = A.toIdeal`, then
`Set.range (comapSpace φ)` equals `hull (kerSemisubtractiveIdeal φ)`. -/
theorem range_comapSpace_eq_hull_ker_of_saturated {S T : Type*} [CommSemiring S] [CommSemiring T]
    {φ : S →+* T}
    (hmap : ∀ A ∈ hull (kerSemisubtractiveIdeal φ), IsSemisubtractive (Ideal.map φ A.toIdeal))
    (hcomap : ∀ A ∈ hull (kerSemisubtractiveIdeal φ),
      Ideal.comap φ (Ideal.map φ A.toIdeal) = A.toIdeal) :
    Set.range (comapSpace φ) = hull (kerSemisubtractiveIdeal φ) := by
  refine subset_antisymm (range_comapSpace_subset_hull_ker φ) fun A hA ↦ ?_
  refine ⟨⟨Ideal.map φ A.toIdeal, hmap A hA⟩, SemisubtractiveIdeal.ext ?_⟩
  simpa [comapSpace_apply, toIdeal_comap] using hcomap A hA

/-- When `φ : S →+* T` is surjective and every `A ∈ hull (kerSemisubtractiveIdeal φ)` has
semisubtractive saturated image under `φ`, `SemisubtractiveIdeal T` is homeomorphic to the closed
subspace `hull (kerSemisubtractiveIdeal φ)`. -/
noncomputable def homeomorphHullKerOfSaturated {S T : Type*} [CommSemiring S] [CommSemiring T]
    {φ : S →+* T} (hφ : Function.Surjective φ)
    (hmap : ∀ A ∈ hull (kerSemisubtractiveIdeal φ), IsSemisubtractive (Ideal.map φ A.toIdeal))
    (hcomap : ∀ A ∈ hull (kerSemisubtractiveIdeal φ),
      Ideal.comap φ (Ideal.map φ A.toIdeal) = A.toIdeal) :
    SemisubtractiveIdeal T ≃ₜ hull (kerSemisubtractiveIdeal φ) :=
  (homeomorphRangeComapSpace hφ).trans
    (Homeomorph.setCongr (range_comapSpace_eq_hull_ker_of_saturated hmap hcomap))

/-- Applying `homeomorphHullKerOfSaturated` yields `comapSpace φ B` in
`SemisubtractiveIdeal S`. -/
@[simp]
theorem coe_homeomorphHullKerOfSaturated_apply {S T : Type*} [CommSemiring S] [CommSemiring T]
    {φ : S →+* T} (hφ : Function.Surjective φ)
    (hmap : ∀ A ∈ hull (kerSemisubtractiveIdeal φ), IsSemisubtractive (Ideal.map φ A.toIdeal))
    (hcomap : ∀ A ∈ hull (kerSemisubtractiveIdeal φ),
      Ideal.comap φ (Ideal.map φ A.toIdeal) = A.toIdeal)
    (B : SemisubtractiveIdeal T) :
    (homeomorphHullKerOfSaturated hφ hmap hcomap B : SemisubtractiveIdeal S) = comapSpace φ B :=
  rfl

/-- When `φ : S →+* T` is surjective and `addInvSet S = Set.univ` (so `S` and `T` are rings),
`SemisubtractiveIdeal T` is homeomorphic to the closed subspace `hull (kerSemisubtractiveIdeal φ)`
of `SemisubtractiveIdeal S`. -/
noncomputable def homeomorphHullKerOfAddInvSetEqUniv {S T : Type*}
    [CommSemiring S] [CommSemiring T] {φ : S →+* T} (hφ : Function.Surjective φ)
    (hV : addInvSet S = Set.univ) :
    SemisubtractiveIdeal T ≃ₜ hull (kerSemisubtractiveIdeal φ) :=
  have hVT : addInvSet T = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨x, rfl⟩ := hφ y
    obtain ⟨z, hz⟩ := mem_addInvSet.mp (hV ▸ Set.mem_univ x)
    exact mem_addInvSet.mpr ⟨φ z, by rw [← map_add, hz, map_zero]⟩
  have hmap : ∀ A ∈ hull (kerSemisubtractiveIdeal φ), IsSemisubtractive (Ideal.map φ A.toIdeal) :=
    fun A _ ↦ isSemisubtractive_of_addInvSet_eq_univ hVT (Ideal.map φ A.toIdeal)
  have hcomap : ∀ A ∈ hull (kerSemisubtractiveIdeal φ),
      Ideal.comap φ (Ideal.map φ A.toIdeal) = A.toIdeal := by
    intro A hA
    refine le_antisymm (fun x hx ↦ ?_) Ideal.le_comap_map
    obtain ⟨a, haA, hax⟩ := (mem_map_iff_of_surjective hφ).mp (Ideal.mem_comap.mp hx)
    have haV : a ∈ addInvSet S := hV ▸ Set.mem_univ a
    have hker : x + addInv haV ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_add, ← hax, ← map_add, add_addInv haV, map_zero]
    have hkerA : x + addInv haV ∈ A.toIdeal := by
      have hsub := toIdeal_le_toIdeal.mpr (mem_hull.mp hA)
      rw [toIdeal_kerSemisubtractiveIdeal] at hsub
      exact hsub hker
    have hx_eq : (x + addInv haV) + a = x := by
      rw [add_assoc, addInv_add haV, add_zero]
    exact hx_eq ▸ A.toIdeal.add_mem hkerA haA
  homeomorphHullKerOfSaturated hφ hmap hcomap

/-- Applying `homeomorphHullKerOfAddInvSetEqUniv` yields `comapSpace φ B` in
`SemisubtractiveIdeal S`. -/
@[simp]
theorem coe_homeomorphHullKerOfAddInvSetEqUniv_apply {S T : Type*}
    [CommSemiring S] [CommSemiring T] {φ : S →+* T} (hφ : Function.Surjective φ)
    (hV : addInvSet S = Set.univ) (B : SemisubtractiveIdeal T) :
    (homeomorphHullKerOfAddInvSetEqUniv hφ hV B : SemisubtractiveIdeal S) = comapSpace φ B :=
  rfl

/-! #### Density of the image of `comapSpace φ` (Proposition 2.28(3)) -/

/-- The closure of the range of `comapSpace φ` in `SemisubtractiveIdeal S` is
`hull (kerSemisubtractiveIdeal φ)`. -/
theorem closure_range_comapSpace {S T : Type*} [CommSemiring S] [CommSemiring T] (φ : S →+* T) :
    closure (Set.range (comapSpace φ)) = hull (kerSemisubtractiveIdeal φ) := by
  refine subset_antisymm (closure_minimal (range_comapSpace_subset_hull_ker φ) (isClosed_hull _)) ?_
  have hker_mem : kerSemisubtractiveIdeal φ ∈ Set.range (comapSpace φ) := by
    refine ⟨⊥, SemisubtractiveIdeal.ext ?_⟩
    rw [comapSpace_apply, toIdeal_comap, toIdeal_bot, toIdeal_kerSemisubtractiveIdeal,
      RingHom.ker_eq_comap_bot]
  rw [← closure_singleton_eq_hull]
  exact closure_mono (Set.singleton_subset_iff.mpr hker_mem)

/-- The image `Set.range (comapSpace φ)` is dense in `SemisubtractiveIdeal S` if and only if
`RingHom.ker φ ≤ ⨅ A : SemisubtractiveIdeal S, A.toIdeal`. -/
theorem dense_range_comapSpace_iff {S T : Type*} [CommSemiring S] [CommSemiring T]
    (φ : S →+* T) :
    Dense (Set.range (comapSpace φ)) ↔
      RingHom.ker φ ≤ ⨅ A : SemisubtractiveIdeal S, A.toIdeal := by
  rw [dense_iff_closure_eq, closure_range_comapSpace]
  constructor
  · intro h
    refine le_iInf fun A ↦ ?_
    have hA : kerSemisubtractiveIdeal φ ≤ A := mem_hull.mp (h ▸ Set.mem_univ A)
    simpa [toIdeal_kerSemisubtractiveIdeal] using toIdeal_le_toIdeal.mpr hA
  · intro h
    refine Set.eq_univ_iff_forall.mpr fun A ↦ mem_hull.mpr ?_
    rw [← toIdeal_le_toIdeal, toIdeal_kerSemisubtractiveIdeal]
    exact h.trans (iInf_le (fun B : SemisubtractiveIdeal S ↦ B.toIdeal) A)

/-- Since `⊥ : SemisubtractiveIdeal S` is the least semisubtractive ideal of `S`, `comapSpace φ`
has dense range if and only if `RingHom.ker φ = ⊥` (`SSI.tex:592`, Proposition 2.28(3)). -/
theorem dense_range_comapSpace_iff_ker_eq_bot {S T : Type*} [CommSemiring S] [CommSemiring T]
    (φ : S →+* T) :
    Dense (Set.range (comapSpace φ)) ↔ RingHom.ker φ = ⊥ := by
  rw [dense_range_comapSpace_iff]
  refine ⟨fun h ↦ le_bot_iff.mp (h.trans (iInf_le (fun B : SemisubtractiveIdeal S ↦ B.toIdeal) ⊥)),
    fun h ↦ h ▸ bot_le⟩

/-! ### Section 2.6: `s`-congruences -/

/-- The binary relation `~_I` associated to an ideal `I` of a commutative semiring `S`, defined by
`sCongrRel I x y ↔ ∃ d ∈ (I : Set S) ∩ addInvSet S, x = y + d`. -/
def sCongrRel {S : Type*} [CommSemiring S] (I : Ideal S) (x y : S) : Prop :=
  ∃ d ∈ (I : Set S) ∩ addInvSet S, x = y + d

/-- Definitional expansion of `sCongrRel I x y`. -/
theorem sCongrRel_def {S : Type*} [CommSemiring S] (I : Ideal S) (x y : S) :
    sCongrRel I x y ↔ ∃ d ∈ (I : Set S) ∩ addInvSet S, x = y + d :=
  Iff.rfl

/-- `sCongrRel I` is reflexive for every ideal `I` of `S`. -/
theorem sCongrRel_refl {S : Type*} [CommSemiring S] (I : Ideal S) (x : S) :
    sCongrRel I x x :=
  ⟨0, ⟨I.zero_mem, zero_mem_addInvSet S⟩, (add_zero x).symm⟩

/-- When `I` is semisubtractive, `sCongrRel I` is symmetric. -/
theorem sCongrRel_symm {S : Type*} [CommSemiring S] {I : Ideal S} (hI : IsSemisubtractive I)
    {x y : S} (h : sCongrRel I x y) : sCongrRel I y x := by
  obtain ⟨d, ⟨hdI, hdV⟩, rfl⟩ := h
  refine ⟨addInv hdV, ⟨hI (add_addInv hdV) hdI, addInv_mem_addInvSet hdV⟩, ?_⟩
  rw [add_assoc, add_addInv hdV, add_zero]

/-- `sCongrRel I` is transitive for every ideal `I` of `S`. -/
theorem sCongrRel_trans {S : Type*} [CommSemiring S] (I : Ideal S) {x y z : S}
    (hxy : sCongrRel I x y) (hyz : sCongrRel I y z) : sCongrRel I x z := by
  obtain ⟨d₁, ⟨h1I, h1V⟩, rfl⟩ := hxy
  obtain ⟨d₂, ⟨h2I, h2V⟩, rfl⟩ := hyz
  exact ⟨d₂ + d₁, ⟨I.add_mem h2I h1I, add_mem_addInvSet h2V h1V⟩, add_assoc z d₂ d₁⟩

/-- When `I` is semisubtractive, `sCongrRel I` is an equivalence relation on `S`. -/
theorem sCongrRel_equivalence {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : IsSemisubtractive I) : Equivalence (sCongrRel I) where
  refl := sCongrRel_refl I
  symm := @sCongrRel_symm _ _ _ hI
  trans := @sCongrRel_trans _ _ I

/-- `sCongrRel I` is compatible with addition in `S`. -/
theorem sCongrRel_add {S : Type*} [CommSemiring S] (I : Ideal S) {w x y z : S}
    (hwx : sCongrRel I w x) (hyz : sCongrRel I y z) : sCongrRel I (w + y) (x + z) := by
  obtain ⟨d₁, ⟨h1I, h1V⟩, rfl⟩ := hwx
  obtain ⟨d₂, ⟨h2I, h2V⟩, rfl⟩ := hyz
  exact ⟨d₁ + d₂, ⟨I.add_mem h1I h2I, add_mem_addInvSet h1V h2V⟩, add_add_add_comm x d₁ z d₂⟩

/-- `sCongrRel I` is compatible with multiplication in `S`. -/
theorem sCongrRel_mul {S : Type*} [CommSemiring S] (I : Ideal S) {w x y z : S}
    (hwx : sCongrRel I w x) (hyz : sCongrRel I y z) : sCongrRel I (w * y) (x * z) := by
  obtain ⟨d₁, ⟨h1I, h1V⟩, rfl⟩ := hwx
  obtain ⟨d₂, ⟨h2I, h2V⟩, rfl⟩ := hyz
  refine ⟨x * d₂ + d₁ * z + d₁ * d₂,
    ⟨I.add_mem (I.add_mem (I.mul_mem_left x h2I) (I.mul_mem_right z h1I)) (I.mul_mem_left d₁ h2I),
     add_mem_addInvSet
       (add_mem_addInvSet (mul_mem_addInvSet_left x h2V) (mul_mem_addInvSet_right h1V z))
       (mul_mem_addInvSet_left d₁ h2V)⟩, ?_⟩
  ring

/-- The semiring congruence `sRingCon A` (`~_A`) induced by a semisubtractive ideal `A`. -/
def sRingCon {S : Type*} [CommSemiring S] (A : SemisubtractiveIdeal S) : RingCon S where
  r := sCongrRel A.toIdeal
  iseqv := sCongrRel_equivalence A.isSemisubtractive
  add' := sCongrRel_add A.toIdeal
  mul' := sCongrRel_mul A.toIdeal

/-- Elements `x` and `y` are related by `sRingCon A` if and only if `sCongrRel A.toIdeal x y`. -/
@[simp]
theorem sRingCon_apply {S : Type*} [CommSemiring S] (A : SemisubtractiveIdeal S) {x y : S} :
    sRingCon A x y ↔ sCongrRel A.toIdeal x y :=
  Iff.rfl

/-- Equivalent symmetric Bourne-style characterization of `sRingCon A` on `A ∩ 𝒱(S)`
(`SSI.tex:650`): `sRingCon A x y` holds if and only if `x + a₁ = y + a₂` for some
`a₁, a₂ ∈ (A : Set S) ∩ addInvSet S`. -/
theorem sRingCon_iff_exists_add_eq {S : Type*} [CommSemiring S] (A : SemisubtractiveIdeal S)
    {x y : S} :
    sRingCon A x y ↔
      ∃ a₁ ∈ (A : Set S) ∩ addInvSet S, ∃ a₂ ∈ (A : Set S) ∩ addInvSet S, x + a₁ = y + a₂ := by
  rw [sRingCon_apply, sCongrRel_def]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨0, ⟨A.toIdeal.zero_mem, zero_mem_addInvSet S⟩, d, hd, add_zero (y + d)⟩
  · rintro ⟨a₁, ⟨ha₁A, ha₁V⟩, a₂, ⟨ha₂A, ha₂V⟩, hxy⟩
    have hneg₁A : addInv ha₁V ∈ A.toIdeal := A.isSemisubtractive (add_addInv ha₁V) ha₁A
    refine ⟨a₂ + addInv ha₁V,
      ⟨A.toIdeal.add_mem ha₂A hneg₁A, add_mem_addInvSet ha₂V (addInv_mem_addInvSet ha₁V)⟩, ?_⟩
    calc
      x = x + (a₁ + addInv ha₁V) := by rw [add_addInv ha₁V, add_zero]
      _ = (x + a₁) + addInv ha₁V := (add_assoc x a₁ _).symm
      _ = y + (a₂ + addInv ha₁V) := by rw [hxy, add_assoc]

/-! ### The `s`-congruence carrier `SCongruence S` and correspondence maps `Φ`, `Ψ` -/

/-- A semiring congruence `c : RingCon S` is an *`s`-congruence* if it arises as `sRingCon A` for
some semisubtractive ideal `A` of `S`. -/
def IsSCongruence {S : Type*} [CommSemiring S] (c : RingCon S) : Prop :=
  ∃ A : SemisubtractiveIdeal S, c = sRingCon A

/-- Definitional expansion of `IsSCongruence c`. -/
theorem isSCongruence_def {S : Type*} [CommSemiring S] (c : RingCon S) :
    IsSCongruence c ↔ ∃ A : SemisubtractiveIdeal S, c = sRingCon A :=
  Iff.rfl

/-- The type `𝒞_s(S)` of all `s`-congruences on a commutative semiring `S`. -/
def SCongruence (S : Type*) [CommSemiring S] : Type _ :=
  {c : RingCon S // IsSCongruence c}

/-- The canonical map `Φ : SemisubtractiveIdeal S → SCongruence S` sending `A` to `sRingCon A`. -/
def toSCongruence {S : Type*} [CommSemiring S] (A : SemisubtractiveIdeal S) : SCongruence S :=
  ⟨sRingCon A, A, rfl⟩

/-- The zero-class ideal `Ψ(c) = {x ∈ S | c x 0}` of an `s`-congruence `c`, which is always
semisubtractive. -/
def idealOfSCongruence {S : Type*} [CommSemiring S] (c : SCongruence S) :
    SemisubtractiveIdeal S :=
  ⟨{ carrier := {x : S | c.1 x 0}
     zero_mem' := c.1.refl 0
     add_mem' := fun {x y} hx hy ↦ by
       change c.1 (x + y) 0
       simpa using c.1.add hx hy
     smul_mem' := fun r x hx ↦ by
       change c.1 (r * x) 0
       simpa using c.1.mul (c.1.refl r) hx },
   fun x y hxy hx ↦ by
     change c.1 y 0
     have h0y : c.1 0 y := by
       have hadd : c.1 (x + y) (0 + y) := c.1.add hx (c.1.refl y)
       rwa [hxy, zero_add] at hadd
     exact c.1.symm h0y⟩

/-- Membership in `idealOfSCongruence c` holds if and only if `c.1 x 0`. -/
@[simp]
theorem mem_idealOfSCongruence {S : Type*} [CommSemiring S] {c : SCongruence S} {x : S} :
    x ∈ idealOfSCongruence c ↔ c.1 x 0 :=
  Iff.rfl

/-- The underlying ideal of `idealOfSCongruence (toSCongruence A)` equals
`A.toIdeal ⊓ addInvIdeal S`. -/
theorem toIdeal_idealOfSCongruence_toSCongruence {S : Type*} [CommSemiring S]
    (A : SemisubtractiveIdeal S) :
    (idealOfSCongruence (toSCongruence A)).toIdeal = A.toIdeal ⊓ addInvIdeal S := by
  ext x
  rw [mem_toIdeal, mem_idealOfSCongruence, Submodule.mem_inf, mem_toIdeal, mem_addInvIdeal]
  change sRingCon A x 0 ↔ x ∈ A.toIdeal ∧ x ∈ addInvSet S
  rw [sRingCon_apply, sCongrRel_def]
  simp [zero_add]

/-- Every element of `idealOfSCongruence c` admits an additive inverse in `S`. -/
theorem idealOfSCongruence_subset_addInvSet {S : Type*} [CommSemiring S] (c : SCongruence S) :
    (idealOfSCongruence c : Set S) ⊆ addInvSet S := by
  intro x hx
  obtain ⟨A, hA⟩ := c.2
  have hc : c = toSCongruence A := Subtype.ext hA
  have hx' : x ∈ idealOfSCongruence (toSCongruence A) := hc ▸ hx
  rw [← mem_toIdeal, toIdeal_idealOfSCongruence_toSCongruence, Submodule.mem_inf,
    mem_addInvIdeal] at hx'
  exact hx'.2

/-- Applying `toSCongruence` after `idealOfSCongruence` recovers `c` unconditionally. -/
theorem toSCongruence_idealOfSCongruence {S : Type*} [CommSemiring S] (c : SCongruence S) :
    toSCongruence (idealOfSCongruence c) = c := by
  obtain ⟨A, hA⟩ := c.2
  have hc : c = toSCongruence A := Subtype.ext hA
  rw [hc]
  apply Subtype.ext
  ext x y
  change sRingCon (idealOfSCongruence (toSCongruence A)) x y ↔ sRingCon A x y
  simp only [sRingCon_apply, sCongrRel_def, Set.mem_inter_iff, SetLike.mem_coe,
    toIdeal_idealOfSCongruence_toSCongruence, Submodule.mem_inf, mem_addInvIdeal]
  exact ⟨fun ⟨d, ⟨⟨hdA, hdV⟩, _⟩, hxy⟩ ↦ ⟨d, ⟨hdA, hdV⟩, hxy⟩,
    fun ⟨d, ⟨hdA, hdV⟩, hxy⟩ ↦ ⟨d, ⟨⟨hdA, hdV⟩, hdV⟩, hxy⟩⟩

/-! ### Counterexamples and sharp repaired bijections for Theorem 2.30 -/

/-- On `S = ℕ`, `toSCongruence` is not injective because `toSCongruence ⊥ = toSCongruence ⊤`. -/
theorem not_injective_toSCongruence_nat :
    ¬ Function.Injective (toSCongruence (S := ℕ)) := by
  intro hinj
  have hVnat : addInvSet ℕ = {0} := by
    ext n
    simp only [mem_addInvSet, Set.mem_singleton_iff]
    exact ⟨fun ⟨m, hm⟩ ↦ by omega, fun hn ↦ ⟨0, by omega⟩⟩
  have heq : toSCongruence (⊥ : SemisubtractiveIdeal ℕ) = toSCongruence ⊤ := by
    apply Subtype.ext
    ext x y
    simp only [toSCongruence, sRingCon_apply, sCongrRel_def, Set.mem_inter_iff,
      SetLike.mem_coe, hVnat, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d, ⟨_, rfl⟩, rfl⟩
      exact ⟨0, ⟨trivial, rfl⟩, rfl⟩
    · rintro ⟨d, ⟨_, rfl⟩, rfl⟩
      exact ⟨0, ⟨(⊥ : SemisubtractiveIdeal ℕ).toIdeal.zero_mem, rfl⟩, rfl⟩
  exact bot_ne_top (hinj heq)

/-- Counterexample showing that a nontrivial commutative semiring `S` need not admit any bijection
between `SemisubtractiveIdeal S` and `SCongruence S`, witnessed by the two-element Boolean
semifield `BoolSemifield`. -/
theorem exists_isEmpty_semisubtractiveIdeal_equiv_sCongruence :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S),
      IsEmpty (SemisubtractiveIdeal S ≃ SCongruence S) := by
  have hVbool : addInvSet BoolSemifield = {0} := by
    ext x
    rw [mem_addInvSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hxy⟩
      exact (IsZeroSumFree.eq_zero_of_add_eq_zero hxy).1
    · rintro rfl
      exact ⟨0, add_zero 0⟩
  have hsub : Subsingleton (SCongruence BoolSemifield) := by
    refine ⟨fun c₁ c₂ ↦ Subtype.ext ?_⟩
    obtain ⟨A₁, h₁⟩ := c₁.2
    obtain ⟨A₂, h₂⟩ := c₂.2
    ext x y
    rw [h₁, h₂]
    simp only [sRingCon_apply, sCongrRel_def, Set.mem_inter_iff, hVbool, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d, ⟨_, rfl⟩, rfl⟩
      exact ⟨0, ⟨A₂.toIdeal.zero_mem, rfl⟩, rfl⟩
    · rintro ⟨d, ⟨_, rfl⟩, rfl⟩
      exact ⟨0, ⟨A₁.toIdeal.zero_mem, rfl⟩, rfl⟩
  refine ⟨BoolSemifield, inferInstance, inferInstance, ⟨fun e ↦ ?_⟩⟩
  exact bot_ne_top
    (e.injective (Subsingleton.elim (e (⊥ : SemisubtractiveIdeal BoolSemifield)) (e ⊤)))

/-- Sharp repaired bijection for `s`-congruences: `SCongruence S` is in canonical bijection with
semisubtractive ideals contained in `addInvSet S`. -/
def sCongruenceEquivSubAddInv (S : Type*) [CommSemiring S] :
    {A : SemisubtractiveIdeal S // (A : Set S) ⊆ addInvSet S} ≃ SCongruence S where
  toFun A := toSCongruence A.1
  invFun c := ⟨idealOfSCongruence c, idealOfSCongruence_subset_addInvSet c⟩
  left_inv A := by
    apply Subtype.ext
    apply SemisubtractiveIdeal.ext
    rw [toIdeal_idealOfSCongruence_toSCongruence]
    exact inf_eq_left.mpr fun x hx ↦ mem_addInvIdeal.mpr (A.2 hx)
  right_inv := toSCongruence_idealOfSCongruence

/-- Evaluation of `sCongruenceEquivSubAddInv S`. -/
@[simp]
theorem sCongruenceEquivSubAddInv_apply (S : Type*) [CommSemiring S]
    (A : {A : SemisubtractiveIdeal S // (A : Set S) ⊆ addInvSet S}) :
    sCongruenceEquivSubAddInv S A = toSCongruence A.1 :=
  rfl

/-- Evaluation of the inverse of `sCongruenceEquivSubAddInv S`. -/
@[simp]
theorem sCongruenceEquivSubAddInv_symm_apply (S : Type*) [CommSemiring S]
    (c : SCongruence S) :
    (sCongruenceEquivSubAddInv S).symm c =
      ⟨idealOfSCongruence c, idealOfSCongruence_subset_addInvSet c⟩ :=
  rfl

/-- The canonical map `toSCongruence : SemisubtractiveIdeal S → SCongruence S` is bijective if and
only if `addInvSet S = Set.univ` (i.e., `S` is a ring). -/
theorem bijective_toSCongruence_iff_addInvSet_eq_univ (S : Type*) [CommSemiring S] :
    Function.Bijective (toSCongruence (S := S)) ↔ addInvSet S = Set.univ := by
  constructor
  · intro hbij
    let V : SemisubtractiveIdeal S :=
      ⟨addInvIdeal S, fun x y hxy _ ↦ mem_addInvIdeal.mpr ⟨x, add_comm y x ▸ hxy⟩⟩
    have hVtop : toSCongruence V = toSCongruence ⊤ := by
      apply Subtype.ext
      ext x y
      simp only [toSCongruence, sRingCon_apply, sCongrRel_def, Set.mem_inter_iff,
        SetLike.mem_coe]
      change (∃ d, (d ∈ addInvIdeal S ∧ d ∈ addInvSet S) ∧ x = y + d) ↔
        ∃ d, (d ∈ (⊤ : Ideal S) ∧ d ∈ addInvSet S) ∧ x = y + d
      simp [mem_addInvIdeal]
    have hV_eq_top : V = ⊤ := hbij.injective hVtop
    have hI_eq_top : addInvIdeal S = ⊤ := congrArg SemisubtractiveIdeal.toIdeal hV_eq_top
    rw [Set.eq_univ_iff_forall]
    intro x
    rw [← mem_addInvIdeal, hI_eq_top]
    exact Submodule.mem_top
  · intro hV
    have hleft : Function.LeftInverse (idealOfSCongruence (S := S)) toSCongruence := fun A ↦ by
      apply SemisubtractiveIdeal.ext
      rw [toIdeal_idealOfSCongruence_toSCongruence]
      exact inf_eq_left.mpr fun x _ ↦ mem_addInvIdeal.mpr (hV ▸ Set.mem_univ x)
    exact Function.bijective_iff_has_inverse.mpr
      ⟨idealOfSCongruence, hleft, toSCongruence_idealOfSCongruence⟩

end Papers.arxiv_2409_16192
