/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Brennan, Susan Morey, "Regular
   Edges, Matchings and Hilbert Series", arXiv:2412.10335, https://arxiv.org/abs/2412.10335,
   DOI: https://doi.org/10.1007/s10801-025-01495-3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Papers.arxiv_2412_10335.Defs

import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Associated Primes, Regular Edge Sums, and Graded Contraction Quotients

This module establishes the commutative-algebraic backbone for the formalization of Brennan and
Morey, *Regular Edges, Matchings and Hilbert Series* (`arXiv:2412.10335`,
DOI `10.1007/s10801-025-01495-3`):

1. **Exact associated primes of monomial ideals and edge rings**:
   - `exists_coordVarIdeal_and_colon_monomial_of_mem_associatedPrimes`: every associated prime of
     a monomial ideal in `MvPolynomial V k` (`[Field k] [Finite V]`) is a coordinate prime
     `MvPolynomial.coordVarIdeal k Q` and equals `I.colon {monomial m 1}` with `monomial m 1 ∉ I`.
   - `LoopGraph.mem_associatedPrimes_edgeRing_iff`: exact combinatorial characterization of
     `associatedPrimes (MvPolynomial V k) (G.EdgeRing k)` for graphs potentially with loops.
   - `exists_maximalIndepSet_superset` and
     `LoopGraph.coordVarIdeal_mem_associatedPrimes_of_maximalIndepSet`.
   - `SimpleGraph.mem_associatedPrimes_edgeRing_iff`: for simple graphs, the associated primes of
     `G.EdgeRing k` are precisely the coordinate primes of minimal vertex covers.
2. **Coordinate prime membership and regular edge sums** (Lemma `\label{regular sums}`):
   - `mul_X_mem_coordVarIdeal_sq_iff`, `X_add_X_mem_coordVarIdeal_iff`, and
     `X_sub_X_mem_coordVarIdeal_iff`.
   - `LoopGraph.isRegularEdge_iff_forall_coordVarIdeal`, `LoopGraph.isRegularEdge_tfae`, and
     `isRegularEdge_tfae`: an edge `{x, y}` is regular iff `x + y` is a non-zero-divisor on the
     edge ring iff `x - y` is a non-zero-divisor on the edge ring.
3. **Graded quotient isomorphisms for edge contraction and partial polarization**:
   - `LoopGraph.quotientContractEdgeEquiv` and `LoopGraph.quotientContractEdgeEquiv_map_grade`.
   - `LoopGraph.quotientPolarizeEdgeEquiv` and `LoopGraph.quotientPolarizeEdgeEquiv_map_grade`.
   - `LoopGraph.IsDisjointEdgeList`, `LoopGraph.quotientContractEdgesEquiv`, and
     `LoopGraph.quotientContractEdgesEquiv_map_grade`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_10335

open SimpleGraph MvPolynomial

/-! ### 1. Associated Primes of Monomial Ideals and Edge Rings -/

section MonomialAssociatedPrimes

/-- A coordinate variable `X v` belongs to `MvPolynomial.coordVarIdeal R Q` iff `v ∈ Q`. -/
theorem X_mem_coordVarIdeal_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {Q : Set V} {v : V} :
    (X v : MvPolynomial V R) ∈ MvPolynomial.coordVarIdeal R Q ↔ v ∈ Q := by
  classical
  rw [MvPolynomial.mem_coordVarIdeal_iff]
  constructor
  · intro h
    have hv : Finsupp.single v 1 ∈ (X v : MvPolynomial V R).support := by
      rw [mem_support_iff, MvPolynomial.coeff_X]; simp
    obtain ⟨i, hiQ, hi⟩ := h _ hv
    have hiv : i = v := by by_contra hne; exact hi (Finsupp.single_eq_of_ne hne)
    exact hiv ▸ hiQ
  · intro hv m hm
    rw [mem_support_iff, MvPolynomial.coeff_X] at hm
    have hmeq : Finsupp.single v 1 = m := by
      by_contra hne; exact hm (ite_eq_right hne)
    subst hmeq
    exact ⟨v, hv, by simp⟩

private lemma associatedPrimes_quotient_inf_subset {A ι : Type*} [CommRing A]
    (s : Finset ι) (f : ι → Ideal A) :
    associatedPrimes A (A ⧸ s.inf f) ⊆ ⋃ a ∈ s, associatedPrimes A (A ⧸ f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    have : Subsingleton (A ⧸ (∅ : Finset ι).inf f) :=
      Ideal.Quotient.subsingleton_iff.mpr Finset.inf_empty
    rw [associatedPrimes.eq_empty_of_subsingleton]
  | @insert a t _ ih =>
    rw [Finset.inf_insert]
    let ψ : A →ₗ[A] (A ⧸ f a) × (A ⧸ t.inf f) :=
      (Ideal.Quotient.mkₐ A (f a)).toLinearMap.prod
        (Ideal.Quotient.mkₐ A (t.inf f)).toLinearMap
    have hker : f a ⊓ t.inf f ≤ LinearMap.ker ψ := fun r hr ↦ by
      rw [LinearMap.mem_ker, Prod.ext_iff]
      exact ⟨Ideal.Quotient.eq_zero_iff_mem.mpr hr.1, Ideal.Quotient.eq_zero_iff_mem.mpr hr.2⟩
    let φ : A ⧸ (f a ⊓ t.inf f) →ₗ[A] (A ⧸ f a) × (A ⧸ t.inf f) :=
      Submodule.liftQ (f a ⊓ t.inf f) ψ hker
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      induction x using Submodule.Quotient.induction_on with | _ r =>
      induction y using Submodule.Quotient.induction_on with | _ r' =>
      have h1 : Ideal.Quotient.mk (f a) r = Ideal.Quotient.mk (f a) r' := congrArg Prod.fst hxy
      have h2 : Ideal.Quotient.mk (t.inf f) r = Ideal.Quotient.mk (t.inf f) r' :=
        congrArg Prod.snd hxy
      rw [Ideal.Quotient.eq] at h1 h2
      exact Ideal.Quotient.eq.mpr ⟨h1, h2⟩
    have hsub : associatedPrimes A (A ⧸ (f a ⊓ t.inf f)) ⊆
        associatedPrimes A (A ⧸ f a) ∪ associatedPrimes A (A ⧸ t.inf f) :=
      (associatedPrimes.subset_of_injective hφ_inj).trans_eq
        (associatedPrimes.prod A (A ⧸ f a) (A ⧸ t.inf f))
    refine hsub.trans ?_
    rintro P (hPa | hPt)
    · exact Set.mem_biUnion (Finset.mem_insert_self a t) hPa
    · obtain ⟨b, hbt, hPb⟩ := Set.mem_iUnion₂.mp (ih hPt)
      exact Set.mem_biUnion (Finset.mem_insert_of_mem hbt) hPb

private lemma colon_bot_quotient_mk {A : Type*} [CommRing A] (I : Ideal A) (f : A) :
    (⊥ : Submodule A (A ⧸ I)).colon ({Ideal.Quotient.mk I f} : Set (A ⧸ I)) =
      I.colon ({f} : Set A) := by
  ext g
  simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change g • Ideal.Quotient.mk I f = 0 ↔ g * f ∈ I
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  rfl

/-- Every associated prime of a monomial ideal `I` in `MvPolynomial V k` over a field `k` with
finite `V` is a coordinate prime `coordVarIdeal k Q` and equals `I.colon {monomial m 1}` for some
monomial `monomial m 1 ∉ I`. -/
theorem exists_coordVarIdeal_and_colon_monomial_of_mem_associatedPrimes
    {V k : Type*} [Finite V] [Field k] {I : Ideal (MvPolynomial V k)}
    (hI : MvPolynomial.IsMonomialIdeal I) {P : Ideal (MvPolynomial V k)}
    (hP : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I)) :
    (∃ Q : Set V, P = MvPolynomial.coordVarIdeal k Q) ∧
      ∃ m : V →₀ ℕ, monomial m (1 : k) ∉ I ∧ P = I.colon {monomial m (1 : k)} := by
  classical
  have : IsNoetherianRing (MvPolynomial V k) :=
    MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  have hne : I ≠ ⊤ := fun htop ↦ by
    have : Subsingleton (MvPolynomial V k ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr htop
    rw [associatedPrimes.eq_empty_of_subsingleton] at hP; exact hP
  obtain ⟨s, _, hIeq, hprim⟩ := hI.exists_finset_inf_purePowerIdeal_isPrimary hne
  have hP_coord : ∃ Q : Set V, P = MvPolynomial.coordVarIdeal k Q := by
    have hP' : P ∈ associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ s.inf (MvPolynomial.purePowerIdeal k)) := by rwa [← hIeq]
    obtain ⟨a, has, hPa⟩ := Set.mem_iUnion₂.mp (associatedPrimes_quotient_inf_subset s _ hP')
    rw [associatedPrimes.eq_singleton_of_isPrimary (hprim a has), Set.mem_singleton_iff,
      MvPolynomial.radical_purePowerIdeal] at hPa
    exact ⟨(a.support : Set V), hPa⟩
  refine ⟨hP_coord, ?_⟩
  obtain ⟨Q, hPQ⟩ := hP_coord
  obtain ⟨hPprime, x, hx⟩ := isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp hP)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [colon_bot_quotient_mk] at hx
  let T : Finset (V →₀ ℕ) := f.support.filter fun m ↦ monomial m (1 : k) ∉ I
  have hle_each : ∀ m ∈ T, P ≤ I.colon {monomial m (1 : k)} := by
    intro m hm
    have hm_supp : m ∈ f.support := (Finset.mem_filter.mp hm).1
    rw [hPQ, MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hvQ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton]
    have hXvP : (X v : MvPolynomial V k) ∈ P := by
      rw [hPQ]; exact X_mem_coordVarIdeal_iff.mpr hvQ
    rw [hx, Submodule.mem_colon_singleton] at hXvP
    have hcoeff : (X v * f).coeff (Finsupp.single v 1 + m) ≠ 0 := by
      rw [MvPolynomial.coeff_X_mul]; exact mem_support_iff.mp hm_supp
    have hmon : monomial (Finsupp.single v 1 + m) (1 : k) ∈ I :=
      (hI.mem_iff.mp hXvP) _ (mem_support_iff.mpr hcoeff)
    simpa [X, monomial_mul_monomial] using hmon
  have hinf_le : T.inf (fun m ↦ I.colon {monomial m (1 : k)}) ≤ P := by
    intro g hg
    rw [hx, Submodule.mem_colon_singleton]
    change g * f ∈ I
    rw [f.as_sum, Finset.mul_sum]
    refine Ideal.sum_mem I fun m hm ↦ ?_
    have hsplit : g * monomial m (f.coeff m) = C (f.coeff m) * (g * monomial m (1 : k)) := by
      rw [← mul_left_comm, C_mul_monomial, mul_one]
    rw [hsplit]
    by_cases hmI : monomial m (1 : k) ∈ I
    · exact Ideal.mul_mem_left I _ (Ideal.mul_mem_left I g hmI)
    · have hmT : m ∈ T := Finset.mem_filter.mpr ⟨hm, hmI⟩
      have hg_m : g ∈ I.colon {monomial m (1 : k)} :=
        (Finset.inf_le hmT : T.inf _ ≤ I.colon {monomial m (1 : k)}) hg
      exact Ideal.mul_mem_left I _ (Submodule.mem_colon_singleton.mp hg_m)
  obtain ⟨m, hmT, hm_le⟩ := (Ideal.IsPrime.inf_le' hPprime).mp hinf_le
  exact ⟨m, (Finset.mem_filter.mp hmT).2, le_antisymm (hle_each m hmT) hm_le⟩

/-- Every independent set of a finite simple graph is contained in a maximal independent set. -/
theorem exists_maximalIndepSet_superset {V : Type*} [Finite V]
    {G : SimpleGraph V} {T : Set V} (hT : G.IsIndepSet T) :
    ∃ S : Set V, T ⊆ S ∧ Maximal G.IsIndepSet S := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let cand : Finset (Finset V) :=
    Finset.univ.filter fun s ↦ T ⊆ (s : Set V) ∧ G.IsIndepSet (s : Set V)
  have hne : cand.Nonempty := ⟨T.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,
    by simpa using hT⟩⟩
  obtain ⟨m, hm_mem, hmax⟩ := cand.exists_max_image Finset.card hne
  obtain ⟨_, hTm, hm_ind⟩ := Finset.mem_filter.mp hm_mem
  refine ⟨(m : Set V), hTm, hm_ind, fun S hS hmS ↦ ?_⟩
  have hS_mem : S.toFinset ∈ cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hTm.trans hmS, by simpa using hS⟩
  have heq : m = S.toFinset := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ Set.mem_toFinset.mpr (hmS hx)) (hmax S.toFinset hS_mem)
  exact fun x hx ↦ heq ▸ Set.mem_toFinset.mpr hx

end MonomialAssociatedPrimes

namespace LoopGraph

section AssociatedPrimes

variable {V : Type*}

/-- Exact combinatorial characterization of the associated primes of `G.EdgeRing k` for a finite
graph potentially with loops over a field `k`. -/
theorem mem_associatedPrimes_edgeRing_iff {k : Type*} [Finite V] [Field k]
    (G : LoopGraph V) (P : Ideal (MvPolynomial V k)) :
    P ∈ associatedPrimes (MvPolynomial V k) (G.EdgeRing k) ↔
      ∃ Q : Set V, P = MvPolynomial.coordVarIdeal k Q ∧
        ∃ S : Set V, G.base.IsIndepSet S ∧
          Q = (S ∩ G.loops) ∪ {w : V | ∃ s ∈ S, G.base.Adj w s} ∧
          G.IsVertexCover Q := by
  classical
  have : IsNoetherianRing (MvPolynomial V k) :=
    MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  constructor
  · intro hP
    obtain ⟨⟨Q, hPQ⟩, m, hm_not, hPcol⟩ :=
      exists_coordVarIdeal_and_colon_monomial_of_mem_associatedPrimes
        (G.isMonomialIdeal_edgeIdeal k) hP
    refine ⟨Q, hPQ, (m.support : Set V), ?_, ?_, ?_⟩
    · intro u hu v hv _ huv
      exact hm_not ((G.monomial_one_mem_edgeIdeal_iff k).mpr <| Or.inl ⟨u, v, huv,
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu),
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)⟩)
    · ext w
      have hw_iff : w ∈ Q ↔ monomial (Finsupp.single w 1 + m) (1 : k) ∈ G.edgeIdeal k := by
        rw [← X_mem_coordVarIdeal_iff (R := k), ← hPQ, hPcol, Submodule.mem_colon_singleton]
        change (X w : MvPolynomial V k) * monomial m 1 ∈ G.edgeIdeal k ↔ _
        rw [X, monomial_mul_monomial, mul_one]
      rw [hw_iff, G.monomial_one_mem_edgeIdeal_iff k]
      constructor
      · rintro (⟨u, v, huv, hu, hv⟩ | ⟨v, hvloop, hv2⟩)
        · right
          by_cases huw : u = w
          · subst huw
            have hmv : 1 ≤ m v := by simpa [Finsupp.single_eq_of_ne huv.ne.symm] using hv
            exact ⟨v, Finsupp.mem_support_iff.mpr (by omega), huv⟩
          · by_cases hvw : v = w
            · subst hvw
              have hmu : 1 ≤ m u := by simpa [Finsupp.single_eq_of_ne huw] using hu
              exact ⟨u, Finsupp.mem_support_iff.mpr (by omega), huv.symm⟩
            · exact absurd ((G.monomial_one_mem_edgeIdeal_iff k).mpr <| Or.inl ⟨u, v, huv,
                by simpa [Finsupp.single_eq_of_ne huw] using hu,
                by simpa [Finsupp.single_eq_of_ne hvw] using hv⟩) hm_not
        · left
          by_cases hvw : v = w
          · subst hvw
            have : 2 ≤ 1 + m v := by simpa using hv2
            exact ⟨Finsupp.mem_support_iff.mpr (by omega), hvloop⟩
          · exact absurd ((G.monomial_one_mem_edgeIdeal_iff k).mpr <|
              Or.inr ⟨v, hvloop, by simpa [Finsupp.single_eq_of_ne hvw] using hv2⟩) hm_not
      · rintro (⟨hwS, hwloop⟩ | ⟨s, hsS, hws⟩)
        · have hmw : 1 ≤ m w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hwS)
          exact Or.inr ⟨w, hwloop, by simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega⟩
        · have hms : 1 ≤ m s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsS)
          exact Or.inl ⟨w, s, hws,
            by simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega,
            by simp only [Finsupp.add_apply]; omega⟩
    · have hI_le_Q : G.edgeIdeal k ≤ MvPolynomial.coordVarIdeal k Q := by
        rw [← hPQ, hPcol]
        exact fun a ha ↦ Submodule.mem_colon_singleton.mpr (Ideal.mul_mem_right _ _ ha)
      have hQprime := MvPolynomial.isPrime_coordVarIdeal k Q
      rw [G.isVertexCover_iff]
      refine ⟨fun u v huv ↦ ?_, fun v hv ↦ ?_⟩
      · have hmul : (X u : MvPolynomial V k) * X v ∈ MvPolynomial.coordVarIdeal k Q :=
          hI_le_Q (G.mul_X_mem_edgeIdeal_of_adj k ((G.adj_iff u v).mpr (Or.inl huv)))
        exact (hQprime.mem_or_mem hmul).imp X_mem_coordVarIdeal_iff.mp X_mem_coordVarIdeal_iff.mp
      · exact X_mem_coordVarIdeal_iff.mp
          (hQprime.mem_of_pow_mem 2 (hI_le_Q (G.X_sq_mem_edgeIdeal_of_loop k hv)))
  · rintro ⟨Q, rfl, S, hS, hQ, hcov⟩
    rw [G.isVertexCover_iff] at hcov
    let m : V →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun v ↦ if v ∈ S then 1 else 0)
    have hm_apply : ∀ v : V, m v = if v ∈ S then 1 else 0 := fun _ ↦ rfl
    have hcol : MvPolynomial.coordVarIdeal k Q = (G.edgeIdeal k).colon {monomial m (1 : k)} := by
      have hmon_Q := MvPolynomial.isMonomialIdeal_coordVarIdeal k Q
      have hmon_col := (G.isMonomialIdeal_edgeIdeal k).isMonomialIdeal_colon_singleton_monomial m
      ext f
      rw [hmon_Q.mem_iff, hmon_col.mem_iff]
      refine forall₂_congr fun α _ ↦ ?_
      rw [Submodule.mem_colon_singleton]
      change monomial α (1 : k) ∈ MvPolynomial.coordVarIdeal k Q ↔
        monomial α (1 : k) * monomial m (1 : k) ∈ G.edgeIdeal k
      rw [monomial_mul_monomial, mul_one, G.monomial_one_mem_edgeIdeal_iff k,
        MvPolynomial.mem_coordVarIdeal_iff]
      have hα_supp : (monomial α (1 : k)).support = {α} := by
        rw [support_monomial, ite_eq_right one_ne_zero]
      simp only [hα_supp, Finset.mem_singleton, forall_eq]
      constructor
      · rintro ⟨w, hwQ, hαw⟩
        rw [hQ] at hwQ
        rcases hwQ with ⟨hwS, hwloop⟩ | ⟨s, hsS, hws⟩
        · exact Or.inr ⟨w, hwloop, by rw [Finsupp.add_apply, hm_apply, ite_eq_left hwS]; omega⟩
        · exact Or.inl ⟨w, s, hws, by rw [Finsupp.add_apply]; omega,
            by rw [Finsupp.add_apply, hm_apply, ite_eq_left hsS]; omega⟩
      · rintro (⟨u, v, huv, hu, hv⟩ | ⟨v, hvloop, hv2⟩)
        · rw [Finsupp.add_apply, hm_apply] at hu hv
          by_cases hαu : α u = 0
          · have huS : u ∈ S := by
              by_contra hnot; rw [ite_eq_right hnot, hαu] at hu; omega
            have hvS : v ∉ S := fun hvS ↦ hS huS hvS huv.ne huv
            have hαv : α v ≠ 0 := by rw [ite_eq_right hvS] at hv; omega
            exact ⟨v, hQ.symm ▸ Or.inr ⟨u, huS, huv.symm⟩, hαv⟩
          · by_cases hαv : α v = 0
            · have hvS : v ∈ S := by
                by_contra hnot; rw [ite_eq_right hnot, hαv] at hv; omega
              exact ⟨u, hQ.symm ▸ Or.inr ⟨v, hvS, huv⟩, hαu⟩
            · exact (hcov.1 huv).elim (fun h ↦ ⟨u, h, hαu⟩) (fun h ↦ ⟨v, h, hαv⟩)
        · rw [Finsupp.add_apply, hm_apply] at hv2
          exact ⟨v, hcov.2 hvloop, by split_ifs at hv2 <;> omega⟩
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
    exact ⟨MvPolynomial.isPrime_coordVarIdeal k Q,
      Ideal.Quotient.mk (G.edgeIdeal k) (monomial m 1), by rw [colon_bot_quotient_mk, hcol]⟩

/-- For any maximal independent set `S` of `G.base`, the set
`(S ∩ G.loops) ∪ {w | ∃ s ∈ S, G.base.Adj w s}` is a vertex cover of `G`. -/
theorem isVertexCover_of_maximalIndepSet (G : LoopGraph V) {S : Set V}
    (hS : Maximal G.base.IsIndepSet S) :
    G.IsVertexCover ((S ∩ G.loops) ∪ {w : V | ∃ s ∈ S, G.base.Adj w s}) := by
  have hnot_mem : ∀ v : V, v ∉ S → ∃ s ∈ S, G.base.Adj v s := by
    intro v hvS
    by_contra hnone
    push Not at hnone
    have hins : G.base.IsIndepSet (insert v S) := by
      intro a ha b hb hne hab
      rcases ha with rfl | haS <;> rcases hb with rfl | hbS
      · exact hne rfl
      · exact hnone b hbS hab
      · exact hnone a haS hab.symm
      · exact hS.1 haS hbS hne hab
    exact hvS (hS.2 hins (Set.subset_insert v S) (Set.mem_insert v S))
  rw [G.isVertexCover_iff]
  refine ⟨fun u v huv ↦ ?_, fun v hv ↦ ?_⟩
  · by_cases hu : u ∈ S
    · exact Or.inr (Or.inr ⟨u, hu, huv.symm⟩)
    · exact Or.inl (Or.inr (hnot_mem u hu))
  · by_cases hvS : v ∈ S
    · exact Or.inl ⟨hvS, hv⟩
    · exact Or.inr (hnot_mem v hvS)

/-- For any maximal independent set `S` of `G.base`, the coordinate prime associated to
`(S ∩ G.loops) ∪ N_{G.base}(S)` is an associated prime of `G.EdgeRing k`. -/
theorem coordVarIdeal_mem_associatedPrimes_of_maximalIndepSet (k : Type*) [Finite V] [Field k]
    (G : LoopGraph V) {S : Set V} (hS : Maximal G.base.IsIndepSet S) :
    MvPolynomial.coordVarIdeal k ((S ∩ G.loops) ∪ {w : V | ∃ s ∈ S, G.base.Adj w s}) ∈
      associatedPrimes (MvPolynomial V k) (G.EdgeRing k) :=
  (G.mem_associatedPrimes_edgeRing_iff _).mpr
    ⟨_, rfl, S, hS.1, rfl, G.isVertexCover_of_maximalIndepSet hS⟩

end AssociatedPrimes

end LoopGraph

/-- For a finite simple graph `G` over a field `k`, the associated primes of `G.EdgeRing k` are
precisely the coordinate primes `MvPolynomial.coordVarIdeal k C` where `C` ranges over minimal
vertex covers of `G`. -/
theorem SimpleGraph.mem_associatedPrimes_edgeRing_iff {V k : Type*} [Finite V] [Field k]
    (G : _root_.SimpleGraph V) (P : Ideal (MvPolynomial V k)) :
    P ∈ associatedPrimes (MvPolynomial V k) (G.EdgeRing k) ↔
      ∃ C : Set V, G.IsMinimalVertexCover C ∧ P = MvPolynomial.coordVarIdeal k C := by
  rw [← associatedPrimes_ofSimpleGraph k G,
    (LoopGraph.ofSimpleGraph G).mem_associatedPrimes_edgeRing_iff]
  simp only [LoopGraph.base_ofSimpleGraph, LoopGraph.loops_ofSimpleGraph, Set.inter_empty,
    Set.empty_union, LoopGraph.isVertexCover_ofSimpleGraph_iff]
  constructor
  · rintro ⟨Q, rfl, S, hS, hQ, hcov⟩
    refine ⟨Q, (SimpleGraph.isMinimalVertexCover_iff).mpr ⟨hcov, fun D hD hDQ u huQ ↦ ?_⟩, rfl⟩
    obtain ⟨s, hsS, hus⟩ := hQ ▸ huQ
    rcases hD hus with huD | hsD
    · exact huD
    · obtain ⟨s', hs'S, hss'⟩ := hQ ▸ hDQ hsD
      exact absurd hss' (hS hsS hs'S hss'.ne)
  · rintro ⟨C, hmin, rfl⟩
    rw [SimpleGraph.isMinimalVertexCover_iff] at hmin
    refine ⟨C, rfl, Cᶜ, fun u hu v hv _ huv ↦ (hmin.1 huv).elim hu hv, ?_, hmin.1⟩
    ext u
    constructor
    · intro huC
      by_contra hnone
      have hnone' : ∀ s, s ∉ C → ¬ G.Adj u s := fun s hs h ↦ hnone ⟨s, hs, h⟩
      have hcov' : G.IsVertexCover (C \ {u}) := by
        intro a b hab
        by_cases hau : a = u
        · subst hau
          exact Or.inr ⟨by by_contra hbC; exact hnone' b hbC hab, hab.ne.symm⟩
        · by_cases hbu : b = u
          · subst hbu
            exact Or.inl ⟨by by_contra haC; exact hnone' a haC hab.symm, hab.ne⟩
          · exact (hmin.1 hab).imp (fun ha ↦ ⟨ha, hau⟩) (fun hb ↦ ⟨hb, hbu⟩)
      exact (hmin.2 hcov' Set.sdiff_subset huC).2 rfl
    · rintro ⟨s, hsC, hus⟩
      exact (hmin.1 hus).resolve_right hsC

/-! ### 2. Coordinate Prime Membership and Regular Edge Sums (Lemma `\label{regular sums}`) -/

section RegularSums

/-- `X x * X y ∈ (coordVarIdeal R Q) ^ 2` iff both `x ∈ Q` and `y ∈ Q`. -/
theorem mul_X_mem_coordVarIdeal_sq_iff {V R : Type*} [CommRing R] [Nontrivial R]
    {Q : Set V} {x y : V} :
    (X x : MvPolynomial V R) * X y ∈ (MvPolynomial.coordVarIdeal R Q) ^ 2 ↔ x ∈ Q ∧ y ∈ Q := by
  classical
  rw [sq]
  constructor
  · intro h
    have hmon : Finsupp.single x 1 + Finsupp.single y 1 ∈
        MvPolynomial.monomialUpperSet
          (MvPolynomial.coordVarIdeal R Q * MvPolynomial.coordVarIdeal R Q) := by
      rw [MvPolynomial.mem_monomialUpperSet_iff]
      simpa [X, monomial_mul_monomial] using h
    rw [(MvPolynomial.isMonomialIdeal_coordVarIdeal R Q).mem_monomialUpperSet_mul_iff
      (MvPolynomial.isMonomialIdeal_coordVarIdeal R Q)] at hmon
    obtain ⟨α, hα, β, hβ, hle⟩ := hmon
    rw [MvPolynomial.mem_monomialUpperSet_iff] at hα hβ
    have hsupp_eq : ∀ γ : V →₀ ℕ, (monomial γ (1 : R)).support = {γ} := fun γ ↦ by
      rw [support_monomial, ite_eq_right one_ne_zero]
    obtain ⟨i, hiQ, hαi⟩ : ∃ i ∈ Q, α i ≠ 0 := by
      simpa [hsupp_eq] using (MvPolynomial.mem_coordVarIdeal_iff R).mp hα
    obtain ⟨j, hjQ, hβj⟩ : ∃ j ∈ Q, β j ≠ 0 := by
      simpa [hsupp_eq] using (MvPolynomial.mem_coordVarIdeal_iff R).mp hβ
    have hi_le : α i + β i ≤ (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) i := hle i
    have hj_le : α j + β j ≤ (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) j := hle j
    have hi_eq : i = x ∨ i = y := by
      by_contra hne; push Not at hne
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.1,
        Finsupp.single_eq_of_ne hne.2, add_zero] at hi_le; omega
    have hj_eq : j = x ∨ j = y := by
      by_contra hne; push Not at hne
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.1,
        Finsupp.single_eq_of_ne hne.2, add_zero] at hj_le; omega
    by_cases hxy : x = y
    · subst hxy; rcases hi_eq with rfl | rfl <;> exact ⟨hiQ, hiQ⟩
    · rcases hi_eq with rfl | rfl <;> rcases hj_eq with rfl | rfl
      · simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hxy] at hi_le; omega
      · exact ⟨hiQ, hjQ⟩
      · exact ⟨hjQ, hiQ⟩
      · simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Ne.symm hxy)] at hi_le; omega
  · rintro ⟨hx, hy⟩
    exact Ideal.mul_mem_mul (X_mem_coordVarIdeal_iff.mpr hx) (X_mem_coordVarIdeal_iff.mpr hy)

private lemma single_one_ne_of_ne {V : Type*} {x y : V} (hxy : x ≠ y) :
    Finsupp.single x (1 : ℕ) ≠ Finsupp.single y 1 := fun heq ↦ by
  have h1 := congrArg (fun f : V →₀ ℕ ↦ f x) heq
  simp [Finsupp.single_eq_of_ne hxy] at h1

/-- For distinct vertices `x ≠ y`, `X x + X y ∈ coordVarIdeal R Q` iff `x ∈ Q ∧ y ∈ Q`. -/
theorem X_add_X_mem_coordVarIdeal_iff {V R : Type*} [CommRing R] [Nontrivial R]
    {Q : Set V} {x y : V} (hxy : x ≠ y) :
    (X x : MvPolynomial V R) + X y ∈ MvPolynomial.coordVarIdeal R Q ↔ x ∈ Q ∧ y ∈ Q := by
  classical
  constructor
  · intro h
    rw [MvPolynomial.mem_coordVarIdeal_iff] at h
    have hx_supp : Finsupp.single x 1 ∈ ((X x : MvPolynomial V R) + X y).support := by
      rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      simp [single_one_ne_of_ne hxy.symm]
    have hy_supp : Finsupp.single y 1 ∈ ((X x : MvPolynomial V R) + X y).support := by
      rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      simp [single_one_ne_of_ne hxy]
    obtain ⟨i, hiQ, hi⟩ := h _ hx_supp
    obtain ⟨j, hjQ, hj⟩ := h _ hy_supp
    have hix : i = x := by by_contra hne; exact hi (Finsupp.single_eq_of_ne hne)
    have hjy : j = y := by by_contra hne; exact hj (Finsupp.single_eq_of_ne hne)
    exact ⟨hix ▸ hiQ, hjy ▸ hjQ⟩
  · rintro ⟨hx, hy⟩
    exact Ideal.add_mem _ (X_mem_coordVarIdeal_iff.mpr hx) (X_mem_coordVarIdeal_iff.mpr hy)

/-- For distinct vertices `x ≠ y`, `X x - X y ∈ coordVarIdeal R Q` iff `x ∈ Q ∧ y ∈ Q`. -/
theorem X_sub_X_mem_coordVarIdeal_iff {V R : Type*} [CommRing R] [Nontrivial R]
    {Q : Set V} {x y : V} (hxy : x ≠ y) :
    (X x : MvPolynomial V R) - X y ∈ MvPolynomial.coordVarIdeal R Q ↔ x ∈ Q ∧ y ∈ Q := by
  classical
  constructor
  · intro h
    rw [MvPolynomial.mem_coordVarIdeal_iff] at h
    have hx_supp : Finsupp.single x 1 ∈ ((X x : MvPolynomial V R) - X y).support := by
      rw [mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      simp [single_one_ne_of_ne hxy.symm]
    have hy_supp : Finsupp.single y 1 ∈ ((X x : MvPolynomial V R) - X y).support := by
      rw [mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      simp [single_one_ne_of_ne hxy]
    obtain ⟨i, hiQ, hi⟩ := h _ hx_supp
    obtain ⟨j, hjQ, hj⟩ := h _ hy_supp
    have hix : i = x := by by_contra hne; exact hi (Finsupp.single_eq_of_ne hne)
    have hjy : j = y := by by_contra hne; exact hj (Finsupp.single_eq_of_ne hne)
    exact ⟨hix ▸ hiQ, hjy ▸ hjQ⟩
  · rintro ⟨hx, hy⟩
    exact Ideal.sub_mem _ (X_mem_coordVarIdeal_iff.mpr hx) (X_mem_coordVarIdeal_iff.mpr hy)

private lemma isSMulRegular_edgeRingMk_iff {V R : Type*} [CommRing R] (G : LoopGraph V)
    (f : MvPolynomial V R) :
    IsSMulRegular (G.EdgeRing R) (G.edgeRingMk R f) ↔ IsSMulRegular (G.EdgeRing R) f := by
  have heq : (fun z : G.EdgeRing R ↦ G.edgeRingMk R f • z) = (fun z : G.EdgeRing R ↦ f • z) := by
    funext z; rw [LoopGraph.edgeRingMk_def]
    induction z using Submodule.Quotient.induction_on with | _ p => rfl
  simp only [IsSMulRegular, heq]

private lemma edgeRingVar_ne_zero {V R : Type*} [CommRing R] [Nontrivial R]
    (G : LoopGraph V) (x : V) : G.edgeRingVar R x ≠ 0 := by
  classical
  intro h0
  rw [LoopGraph.edgeRingVar_def, LoopGraph.edgeRingMk_def] at h0
  have hx : (X x : MvPolynomial V R) ∈ G.edgeIdeal R := Ideal.Quotient.eq_zero_iff_mem.mp h0
  rw [G.mem_edgeIdeal_iff R] at hx
  have hsupp : Finsupp.single x 1 ∈ (X x : MvPolynomial V R).support := by
    rw [mem_support_iff, MvPolynomial.coeff_X]; simp
  rcases hx _ hsupp with ⟨u, v, huv, hu, hv⟩ | ⟨v, _, hv2⟩
  · have hux : u = x := by by_contra hne; rw [Finsupp.single_eq_of_ne hne] at hu; omega
    have hvx : v = x := by by_contra hne; rw [Finsupp.single_eq_of_ne hne] at hv; omega
    exact huv.ne (hux.trans hvx.symm)
  · by_cases hvx : v = x
    · subst hvx; simp at hv2
    · rw [Finsupp.single_eq_of_ne hvx] at hv2; omega

/-- Coordinate-prime characterization of regular edges for graphs potentially with loops. -/
theorem LoopGraph.isRegularEdge_iff_forall_coordVarIdeal {V : Type*} (k : Type*)
    [Finite V] [Field k] (G : LoopGraph V) (x y : V) :
    G.IsRegularEdge k x y ↔
      G.Adj x y ∧
        ∀ Q : Set V, MvPolynomial.coordVarIdeal k Q ∈
            associatedPrimes (MvPolynomial V k) (G.EdgeRing k) →
          ¬ (x ∈ Q ∧ y ∈ Q) := by
  rw [G.isRegularEdge_iff k]
  refine and_congr_right fun _ ↦ ⟨fun h Q hQ ↦ ?_, fun h P hP ↦ ?_⟩
  · exact (mul_X_mem_coordVarIdeal_sq_iff (R := k)).not.mp (h _ hQ)
  · obtain ⟨⟨Q, rfl⟩, _⟩ :=
      exists_coordVarIdeal_and_colon_monomial_of_mem_associatedPrimes
        (G.isMonomialIdeal_edgeIdeal k) hP
    exact (mul_X_mem_coordVarIdeal_sq_iff (R := k)).not.mpr (h Q hP)

/-- Lemma `\label{regular sums}` for graphs potentially with loops: an edge `{x, y}` is regular iff
`x + y` is regular on `G.EdgeRing k` iff `x - y` is regular on `G.EdgeRing k`. -/
theorem LoopGraph.isRegularEdge_tfae {V : Type*} (k : Type*) [Finite V] [Field k]
    (G : LoopGraph V) {x y : V} (hadj : G.Adj x y) :
    List.TFAE
      [ G.IsRegularEdge k x y,
        IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x + G.edgeRingVar k y),
        IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x - G.edgeRingVar k y) ] := by
  have : IsNoetherianRing (MvPolynomial V k) :=
    MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  by_cases hxy : x = y
  · subst hxy
    have hloop : x ∈ G.loops := (G.adj_self_iff x).mp hadj
    have hnot1 : ¬ G.IsRegularEdge k x x := by
      rw [G.isRegularEdge_iff_forall_coordVarIdeal k]
      rintro ⟨_, hQ⟩
      obtain ⟨S, _, hSmax⟩ := exists_maximalIndepSet_superset (G := G.base) (T := ∅)
        (fun _ ha ↦ ha.elim)
      have hcov := (G.isVertexCover_iff _).mp (G.isVertexCover_of_maximalIndepSet hSmax)
      exact hQ _ (G.coordVarIdeal_mem_associatedPrimes_of_maximalIndepSet k hSmax)
        ⟨hcov.2 hloop, hcov.2 hloop⟩
    have hnot2 : ¬ IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x + G.edgeRingVar k x) := by
      intro hreg
      have hmul : (G.edgeRingVar k x + G.edgeRingVar k x) • G.edgeRingVar k x =
          (G.edgeRingVar k x + G.edgeRingVar k x) • (0 : G.EdgeRing k) := by
        rw [smul_zero, smul_eq_mul, LoopGraph.edgeRingVar_def, ← map_add, ← map_mul,
          LoopGraph.edgeRingMk_def]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [add_mul, ← sq]
        exact Ideal.add_mem _ (G.X_sq_mem_edgeIdeal_of_loop k hloop)
          (G.X_sq_mem_edgeIdeal_of_loop k hloop)
      exact edgeRingVar_ne_zero G x (hreg hmul)
    have hnot3 : ¬ IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x - G.edgeRingVar k x) := by
      intro hreg
      rw [sub_self] at hreg
      have h01 : (0 : G.EdgeRing k) • (1 : G.EdgeRing k) = (0 : G.EdgeRing k) • 0 := by
        rw [zero_smul, zero_smul]
      exact one_ne_zero (hreg h01)
    tfae_have 1 ↔ 2 := iff_of_false hnot1 hnot2
    tfae_have 2 ↔ 3 := iff_of_false hnot2 hnot3
    tfae_finish
  · have hreg_iff : ∀ f : MvPolynomial V k,
        IsSMulRegular (G.EdgeRing k) (G.edgeRingMk k f) ↔
          ∀ P ∈ associatedPrimes (MvPolynomial V k) (G.EdgeRing k), f ∉ P := by
      intro f
      rw [isSMulRegular_edgeRingMk_iff]
      have hbi := biUnion_associatedPrimes_eq_compl_regular (R := MvPolynomial V k)
        (M := G.EdgeRing k)
      have hmem : (∃ P ∈ associatedPrimes (MvPolynomial V k) (G.EdgeRing k), f ∈ P) ↔
          ¬ IsSMulRegular (G.EdgeRing k) f := by
        have h := Set.ext_iff.mp hbi f
        simpa only [Set.mem_iUnion, SetLike.mem_coe, exists_prop, Set.mem_compl_iff,
          Set.mem_ofPred_eq] using h
      rw [← not_iff_not, not_not] at hmem
      simpa only [not_exists, not_and] using hmem.symm
    have hadd : IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x + G.edgeRingVar k y) ↔
        ∀ Q : Set V, MvPolynomial.coordVarIdeal k Q ∈
            associatedPrimes (MvPolynomial V k) (G.EdgeRing k) →
          ¬ (x ∈ Q ∧ y ∈ Q) := by
      rw [LoopGraph.edgeRingVar_def, LoopGraph.edgeRingVar_def, ← map_add, hreg_iff]
      refine ⟨fun h Q hQ ↦ (X_add_X_mem_coordVarIdeal_iff hxy).not.mp (h _ hQ), fun h P hP ↦ ?_⟩
      obtain ⟨⟨Q, rfl⟩, _⟩ :=
        exists_coordVarIdeal_and_colon_monomial_of_mem_associatedPrimes
          (G.isMonomialIdeal_edgeIdeal k) hP
      exact (X_add_X_mem_coordVarIdeal_iff hxy).not.mpr (h Q hP)
    have hsub : IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x - G.edgeRingVar k y) ↔
        ∀ Q : Set V, MvPolynomial.coordVarIdeal k Q ∈
            associatedPrimes (MvPolynomial V k) (G.EdgeRing k) →
          ¬ (x ∈ Q ∧ y ∈ Q) := by
      rw [LoopGraph.edgeRingVar_def, LoopGraph.edgeRingVar_def, ← map_sub, hreg_iff]
      refine ⟨fun h Q hQ ↦ (X_sub_X_mem_coordVarIdeal_iff hxy).not.mp (h _ hQ), fun h P hP ↦ ?_⟩
      obtain ⟨⟨Q, rfl⟩, _⟩ :=
        exists_coordVarIdeal_and_colon_monomial_of_mem_associatedPrimes
          (G.isMonomialIdeal_edgeIdeal k) hP
      exact (X_sub_X_mem_coordVarIdeal_iff hxy).not.mpr (h Q hP)
    have h1 : G.IsRegularEdge k x y ↔
        ∀ Q : Set V, MvPolynomial.coordVarIdeal k Q ∈
            associatedPrimes (MvPolynomial V k) (G.EdgeRing k) →
          ¬ (x ∈ Q ∧ y ∈ Q) := by
      rw [G.isRegularEdge_iff_forall_coordVarIdeal k]; exact and_iff_right hadj
    tfae_have 1 ↔ 2 := h1.trans hadd.symm
    tfae_have 2 ↔ 3 := hadd.trans hsub.symm
    tfae_finish

/-- For an edge `{x, y}` of a graph with loops, `{x, y}` is regular iff `x + y` is regular on
`G.EdgeRing k`. -/
theorem LoopGraph.isRegularEdge_iff_isSMulRegular_add {V : Type*} (k : Type*) [Finite V] [Field k]
    (G : LoopGraph V) {x y : V} (hadj : G.Adj x y) :
    G.IsRegularEdge k x y ↔
      IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x + G.edgeRingVar k y) :=
  (G.isRegularEdge_tfae k hadj).out 1 2

/-- For an edge `{x, y}` of a graph with loops, `{x, y}` is regular iff `x - y` is regular on
`G.EdgeRing k`. -/
theorem LoopGraph.isRegularEdge_iff_isSMulRegular_sub {V : Type*} (k : Type*) [Finite V] [Field k]
    (G : LoopGraph V) {x y : V} (hadj : G.Adj x y) :
    G.IsRegularEdge k x y ↔
      IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x - G.edgeRingVar k y) :=
  (G.isRegularEdge_tfae k hadj).out 1 3

private lemma isSMulRegular_congr_algEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (a : A) :
    IsSMulRegular A a ↔ IsSMulRegular B (e a) := by
  constructor
  · intro h x y hxy
    exact e.symm.injective (h (e.injective (by simpa [smul_eq_mul, map_mul] using hxy)))
  · intro h x y hxy
    exact e.injective (h (by simpa [smul_eq_mul, map_mul] using congrArg e hxy))

/-- Lemma `\label{regular sums}` for simple graphs: an edge `{x, y}` is regular iff `x + y` is
regular on `G.EdgeRing k` iff `x - y` is regular on `G.EdgeRing k`. -/
theorem isRegularEdge_tfae {V : Type*} (k : Type*) [Finite V] [Field k]
    (G : SimpleGraph V) {x y : V} (hadj : G.Adj x y) :
    List.TFAE
      [ IsRegularEdge k G x y,
        IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x + G.edgeRingVar k y),
        IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x - G.edgeRingVar k y) ] := by
  have htfae := (LoopGraph.ofSimpleGraph G).isRegularEdge_tfae k
    ((LoopGraph.adj_ofSimpleGraph_iff G x y).mpr hadj)
  let e : (LoopGraph.ofSimpleGraph G).EdgeRing k ≃ₐ[k] G.EdgeRing k :=
    Ideal.quotientEquivAlgOfEq k (LoopGraph.edgeIdeal_ofSimpleGraph k G)
  have hev : ∀ v : V, e ((LoopGraph.ofSimpleGraph G).edgeRingVar k v) = G.edgeRingVar k v := by
    intro v
    rw [LoopGraph.edgeRingVar_def, LoopGraph.edgeRingMk_def, SimpleGraph.edgeRingVar_def,
      SimpleGraph.edgeRingMk_def]
    exact Ideal.quotientEquivAlgOfEq_mk k (LoopGraph.edgeIdeal_ofSimpleGraph k G) (X v)
  have h1 : IsRegularEdge k G x y ↔ (LoopGraph.ofSimpleGraph G).IsRegularEdge k x y :=
    (loopGraph_isRegularEdge_ofSimpleGraph_iff k G x y).symm
  have h2 : IsSMulRegular ((LoopGraph.ofSimpleGraph G).EdgeRing k)
        ((LoopGraph.ofSimpleGraph G).edgeRingVar k x +
          (LoopGraph.ofSimpleGraph G).edgeRingVar k y) ↔
      IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x + G.edgeRingVar k y) := by
    rw [isSMulRegular_congr_algEquiv e, map_add, hev, hev]
  have h3 : IsSMulRegular ((LoopGraph.ofSimpleGraph G).EdgeRing k)
        ((LoopGraph.ofSimpleGraph G).edgeRingVar k x -
          (LoopGraph.ofSimpleGraph G).edgeRingVar k y) ↔
      IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x - G.edgeRingVar k y) := by
    rw [isSMulRegular_congr_algEquiv e, map_sub, hev, hev]
  tfae_have 1 ↔ 2 := h1.trans ((htfae.out 1 2).trans h2)
  tfae_have 2 ↔ 3 := h2.symm.trans ((htfae.out 2 3).trans h3)
  tfae_finish

/-- For an edge `{x, y}` of a simple graph `G`, `{x, y}` is regular iff `x + y` is regular on
`G.EdgeRing k`. -/
theorem isRegularEdge_iff_isSMulRegular_add {V : Type*} (k : Type*) [Finite V] [Field k]
    (G : SimpleGraph V) {x y : V} (hadj : G.Adj x y) :
    IsRegularEdge k G x y ↔
      IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x + G.edgeRingVar k y) :=
  (isRegularEdge_tfae k G hadj).out 1 2

/-- For an edge `{x, y}` of a simple graph `G`, `{x, y}` is regular iff `x - y` is regular on
`G.EdgeRing k`. -/
theorem isRegularEdge_iff_isSMulRegular_sub {V : Type*} (k : Type*) [Finite V] [Field k]
    (G : SimpleGraph V) {x y : V} (hadj : G.Adj x y) :
    IsRegularEdge k G x y ↔
      IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x - G.edgeRingVar k y) :=
  (isRegularEdge_tfae k G hadj).out 1 3

end RegularSums

/-! ### 3. Graded Quotient Isomorphisms for Edge Contraction and Partial Polarization -/

namespace LoopGraph

section ContractionQuotients

variable {V : Type*}

private lemma liftₐ_mk {R A B : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [Semiring B] [Algebra R B] (I : Ideal A) [I.IsTwoSided] (f : A →ₐ[R] B)
    (hI : ∀ a ∈ I, f a = 0) (x : A) :
    Ideal.Quotient.liftₐ I f hI (Ideal.Quotient.mk I x) = f x := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R I, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

private lemma edgeRingVar_mul_eq_zero {R : Type*} [CommRing R] (G : LoopGraph V) {u v : V}
    (huv : G.Adj u v) : G.edgeRingVar R u * G.edgeRingVar R v = 0 := by
  rw [edgeRingVar_def, edgeRingVar_def, ← map_mul, edgeRingMk_def]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (G.mul_X_mem_edgeIdeal_of_adj R huv)

private lemma map_grade_of_polyHom {W R : Type*} [CommRing R]
    {G : LoopGraph V} {G' : LoopGraph W} {J : Ideal (G.EdgeRing R)}
    (e : (G.EdgeRing R ⧸ J) ≃ₐ[R] G'.EdgeRing R)
    (Φ : MvPolynomial V R →ₐ[R] MvPolynomial W R)
    (Ψ : MvPolynomial W R →ₐ[R] MvPolynomial V R)
    (he_mk : ∀ p : MvPolynomial V R,
      e (Ideal.Quotient.mk J (G.edgeRingMk R p)) = G'.edgeRingMk R (Φ p))
    (hΦ_hom : ∀ (n : ℕ) (p : MvPolynomial V R), p.IsHomogeneous n → (Φ p).IsHomogeneous n)
    (hΨ_hom : ∀ (n : ℕ) (q : MvPolynomial W R), q.IsHomogeneous n → (Ψ q).IsHomogeneous n)
    (hcomp : ∀ q : MvPolynomial W R, Φ (Ψ q) = q) (n : ℕ) :
    (TauCeti.GradedAlgebra.quotientPiece (G.edgeRingGrading R) J n).map e.toLinearMap =
      G'.edgeRingGrading R n := by
  ext z
  simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [TauCeti.GradedAlgebra.mem_quotientPiece_iff] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [edgeRingGrading_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    have hmk : Ideal.Quotient.mk (G.edgeIdeal R) p = G.edgeRingMk R p := by
      rw [edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]
    rw [hmk, he_mk, edgeRingGrading_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff]
    exact ⟨Φ p, hΦ_hom n p hp, by rw [edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]⟩
  · intro hz
    rw [edgeRingGrading_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    refine ⟨Ideal.Quotient.mk J (G.edgeRingMk R (Ψ q)), ?_, ?_⟩
    · rw [TauCeti.GradedAlgebra.mem_quotientPiece_iff]
      refine ⟨G.edgeRingMk R (Ψ q), ?_, rfl⟩
      rw [edgeRingGrading_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff]
      exact ⟨Ψ q, hΨ_hom n q hq, by rw [edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]⟩
    · rw [he_mk, hcomp q, edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]

private noncomputable def contractEdgePolyHom (R : Type*) [CommRing R] {x y : V} (hxy : x ≠ y) :
    MvPolynomial V R →ₐ[R] MvPolynomial {v : V // v ≠ y} R := by
  classical
  exact MvPolynomial.aeval fun v : V ↦
    if hv : v = y then -(X ⟨x, hxy⟩ : MvPolynomial {v : V // v ≠ y} R) else X ⟨v, hv⟩

private lemma isHomogeneous_contractEdgePolyHom {R : Type*} [CommRing R] {x y : V} (hxy : x ≠ y)
    {p : MvPolynomial V R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (contractEdgePolyHom R hxy p).IsHomogeneous n := by
  classical
  rw [contractEdgePolyHom]
  simpa only [one_mul] using hp.aeval (n := 1) _ fun v ↦ by
    split_ifs
    · exact (MvPolynomial.isHomogeneous_X R (⟨x, hxy⟩ : {v : V // v ≠ y})).neg
    · exact MvPolynomial.isHomogeneous_X R _

private lemma contractEdge_phi_ker {R : Type*} [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) :
    ∀ p ∈ G.edgeIdeal R,
      ((G.contractEdge x y).edgeRingMk R).comp (contractEdgePolyHom R hxy) p = 0 := by
  classical
  let G' := G.contractEdge x y
  let φ : MvPolynomial V R →ₐ[R] G'.EdgeRing R :=
    (G'.edgeRingMk R).comp (contractEdgePolyHom R hxy)
  have hle : G.edgeIdeal R ≤ RingHom.ker φ.toRingHom := by
    rw [G.edgeIdeal_eq_span_adj R, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change φ (X u * X v) = 0
    rw [map_mul]
    simp only [φ, contractEdgePolyHom, AlgHom.comp_apply, aeval_X]
    by_cases hu : u = y <;> by_cases hv : v = y
    · rw [dite_eq_left hu, dite_eq_left hv, map_neg, neg_mul_neg, ← edgeRingVar_def]
      exact G'.edgeRingVar_mul_eq_zero
        ((G'.adj_self_iff ⟨x, hxy⟩).mpr (G.mem_contractEdge_loops_self hxy hadj))
    · rw [dite_eq_left hu, dite_eq_right hv, map_neg, neg_mul, neg_eq_zero, ← edgeRingVar_def,
        ← edgeRingVar_def]
      exact G'.edgeRingVar_mul_eq_zero ((G.contractEdge_adj_iff x y ⟨x, hxy⟩ ⟨v, hv⟩).mpr
        (Or.inr (Or.inr (Or.inl ⟨rfl, hu ▸ huv.symm⟩))))
    · rw [dite_eq_right hu, dite_eq_left hv, map_neg, mul_neg, neg_eq_zero, ← edgeRingVar_def,
        ← edgeRingVar_def]
      exact G'.edgeRingVar_mul_eq_zero ((G.contractEdge_adj_iff x y ⟨u, hu⟩ ⟨x, hxy⟩).mpr
        (Or.inr (Or.inl ⟨rfl, hv ▸ huv⟩)))
    · rw [dite_eq_right hu, dite_eq_right hv, ← edgeRingVar_def, ← edgeRingVar_def]
      exact G'.edgeRingVar_mul_eq_zero
        ((G.contractEdge_adj_iff x y ⟨u, hu⟩ ⟨v, hv⟩).mpr (Or.inl huv))
  exact fun p hp ↦ RingHom.mem_ker.mp (hle hp)

private noncomputable def contractEdgeFwd (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) :
    (G.EdgeRing R ⧸ Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y}) →ₐ[R]
      (G.contractEdge x y).EdgeRing R := by
  classical
  let φ := ((G.contractEdge x y).edgeRingMk R).comp (contractEdgePolyHom R hxy)
  let φ₁ := Ideal.Quotient.liftₐ (G.edgeIdeal R) φ (G.contractEdge_phi_ker hxy hadj)
  refine Ideal.Quotient.liftₐ (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y}) φ₁ ?_
  have hle : Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y} ≤ RingHom.ker φ₁.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change φ₁ (G.edgeRingVar R x + G.edgeRingVar R y) = 0
    rw [map_add, edgeRingVar_def, edgeRingVar_def, edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk,
      liftₐ_mk, liftₐ_mk]
    simp [φ, contractEdgePolyHom, hxy]
  exact fun z hz ↦ RingHom.mem_ker.mp (hle hz)

private noncomputable def contractEdgeBwd (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} :
    (G.contractEdge x y).EdgeRing R →ₐ[R]
      (G.EdgeRing R ⧸ Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y}) := by
  let G' := G.contractEdge x y
  let J : Ideal (G.EdgeRing R) := Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y}
  have hxy_quot : Ideal.Quotient.mk J (G.edgeRingVar R x) =
      -Ideal.Quotient.mk J (G.edgeRingVar R y) :=
    eq_neg_of_add_eq_zero_left <| by
      rw [← map_add]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let ψ : MvPolynomial {v : V // v ≠ y} R →ₐ[R] G.EdgeRing R ⧸ J :=
    ((Ideal.Quotient.mkₐ R J).comp (G.edgeRingMk R)).comp
      (MvPolynomial.aeval fun a : {v : V // v ≠ y} ↦ (X a.1 : MvPolynomial V R))
  have hψ_X : ∀ a : {v : V // v ≠ y}, ψ (X a) = Ideal.Quotient.mk J (G.edgeRingVar R a.1) := by
    intro a
    simp only [ψ, AlgHom.comp_apply, aeval_X, ← edgeRingVar_def, Ideal.Quotient.mkₐ_eq_mk]
  refine Ideal.Quotient.liftₐ (G'.edgeIdeal R) ψ ?_
  have hle : G'.edgeIdeal R ≤ RingHom.ker ψ.toRingHom := by
    rw [G'.edgeIdeal_eq_span_adj R, Ideal.span_le]
    rintro _ ⟨a, b, hab, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change ψ (X a * X b) = 0
    rw [map_mul, hψ_X, hψ_X]
    rcases (G.contractEdge_adj_iff x y a b).mp hab with
      h1 | ⟨hb, h2⟩ | ⟨ha, h3⟩ | ⟨ha, hb, hyl⟩
    · rw [← map_mul, G.edgeRingVar_mul_eq_zero h1, map_zero]
    · rw [hb, hxy_quot, mul_neg, ← map_mul, G.edgeRingVar_mul_eq_zero h2, map_zero, neg_zero]
    · rw [ha, hxy_quot, neg_mul, ← map_mul, G.edgeRingVar_mul_eq_zero h3.symm, map_zero, neg_zero]
    · rw [ha, hb, hxy_quot, neg_mul_neg, ← map_mul,
        G.edgeRingVar_mul_eq_zero ((G.adj_self_iff y).mpr hyl), map_zero]
  exact fun q hq ↦ RingHom.mem_ker.mp (hle hq)

private lemma contractEdgeFwd_mk (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) (p : MvPolynomial V R) :
    G.contractEdgeFwd R hxy hadj
        (Ideal.Quotient.mk (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y})
          (G.edgeRingMk R p)) =
      (G.contractEdge x y).edgeRingMk R (contractEdgePolyHom R hxy p) := by
  rw [contractEdgeFwd, liftₐ_mk]
  conv_lhs => arg 2; rw [edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]
  rw [liftₐ_mk]
  rfl

private lemma contractEdgeBwd_var (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (a : {v : V // v ≠ y}) :
    G.contractEdgeBwd R (x := x) (y := y) ((G.contractEdge x y).edgeRingVar R a) =
      Ideal.Quotient.mk (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y})
        (G.edgeRingVar R a.1) := by
  rw [contractEdgeBwd, edgeRingVar_def R (G.contractEdge x y) a,
    edgeRingMk_def R (G.contractEdge x y), Ideal.Quotient.mkₐ_eq_mk, liftₐ_mk]
  simp only [AlgHom.comp_apply, aeval_X, ← edgeRingVar_def, Ideal.Quotient.mkₐ_eq_mk]

/-- Graded `R`-algebra isomorphism
`(G.EdgeRing R ⧸ ⟨x + y⟩) ≃ₐ[R] (G.contractEdge x y).EdgeRing R` for an edge `{x, y}` (`x ≠ y`).
-/
noncomputable def quotientContractEdgeEquiv (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) :
    (G.EdgeRing R ⧸ Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y}) ≃ₐ[R]
      (G.contractEdge x y).EdgeRing R := by
  classical
  refine AlgEquiv.ofAlgHom (G.contractEdgeFwd R hxy hadj) (G.contractEdgeBwd R) ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ← edgeRingMk_def, ← edgeRingVar_def]
    rw [contractEdgeBwd_var, edgeRingVar_def R G a.1, contractEdgeFwd_mk]
    simp only [contractEdgePolyHom, aeval_X, dite_eq_right a.2, ← edgeRingVar_def]
  · apply Ideal.Quotient.algHom_ext
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk, ← edgeRingMk_def]
    rw [contractEdgeFwd_mk]
    simp only [contractEdgePolyHom, aeval_X]
    by_cases hv : v = y
    · rw [dite_eq_left hv, map_neg, ← edgeRingVar_def, map_neg, contractEdgeBwd_var]
      have h0 : Ideal.Quotient.mk (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y})
            (G.edgeRingVar R x) +
          Ideal.Quotient.mk (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y})
            (G.edgeRingVar R y) = 0 := by
        rw [← map_add]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [eq_neg_of_add_eq_zero_left h0, neg_neg, hv, edgeRingVar_def R G y]
    · rw [dite_eq_right hv, ← edgeRingVar_def, contractEdgeBwd_var, edgeRingVar_def R G v]

/-- Evaluation of `quotientContractEdgeEquiv` on a non-removed vertex `v ≠ y`. -/
@[simp]
theorem quotientContractEdgeEquiv_mk_var_of_ne (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y v : V} (hxy : x ≠ y) (hadj : G.Adj x y) (hv : v ≠ y) :
    G.quotientContractEdgeEquiv R hxy hadj
        (Ideal.Quotient.mk (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y})
          (G.edgeRingVar R v)) =
      (G.contractEdge x y).edgeRingVar R ⟨v, hv⟩ := by
  classical
  rw [quotientContractEdgeEquiv, AlgEquiv.ofAlgHom_apply]
  conv_lhs => arg 2; arg 2; rw [edgeRingVar_def]
  rw [contractEdgeFwd_mk]
  simp only [contractEdgePolyHom, aeval_X, dite_eq_right hv, ← edgeRingVar_def]

/-- Evaluation of `quotientContractEdgeEquiv` on the removed vertex `y`. -/
@[simp]
theorem quotientContractEdgeEquiv_mk_var_right (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) :
    G.quotientContractEdgeEquiv R hxy hadj
        (Ideal.Quotient.mk (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y})
          (G.edgeRingVar R y)) =
      -(G.contractEdge x y).edgeRingVar R ⟨x, hxy⟩ := by
  classical
  rw [quotientContractEdgeEquiv, AlgEquiv.ofAlgHom_apply]
  conv_lhs => arg 2; arg 2; rw [edgeRingVar_def]
  rw [contractEdgeFwd_mk, contractEdgePolyHom, aeval_X, dite_eq_left rfl, map_neg,
    ← edgeRingVar_def]

/-- Evaluation of `(quotientContractEdgeEquiv).symm` on a variable `a` of `G.contractEdge x y`. -/
@[simp]
theorem quotientContractEdgeEquiv_symm_var (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) (a : {v : V // v ≠ y}) :
    (G.quotientContractEdgeEquiv R hxy hadj).symm ((G.contractEdge x y).edgeRingVar R a) =
      Ideal.Quotient.mk (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y})
        (G.edgeRingVar R a.1) := by
  apply (G.quotientContractEdgeEquiv R hxy hadj).injective
  rw [AlgEquiv.apply_symm_apply, quotientContractEdgeEquiv_mk_var_of_ne R G hxy hadj a.2]

/-- `LoopGraph.quotientContractEdgeEquiv` preserves the standard `ℕ`-grading in every degree `n`. -/
theorem quotientContractEdgeEquiv_map_grade (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) (n : ℕ) :
    (TauCeti.GradedAlgebra.quotientPiece (G.edgeRingGrading R)
        (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y}) n).map
      (G.quotientContractEdgeEquiv R hxy hadj).toLinearMap =
      (G.contractEdge x y).edgeRingGrading R n := by
  classical
  let Ψ : MvPolynomial {v : V // v ≠ y} R →ₐ[R] MvPolynomial V R :=
    MvPolynomial.aeval fun a : {v : V // v ≠ y} ↦ (X a.1 : MvPolynomial V R)
  refine map_grade_of_polyHom (G.quotientContractEdgeEquiv R hxy hadj)
    (contractEdgePolyHom R hxy) Ψ (fun p ↦ G.contractEdgeFwd_mk R hxy hadj p)
    (fun _ _ hp ↦ isHomogeneous_contractEdgePolyHom hxy hp)
    (fun _ _ hq ↦ by simpa only [one_mul] using hq.aeval (n := 1) _ fun a ↦
      MvPolynomial.isHomogeneous_X R a.1)
    (fun q ↦ AlgHom.congr_fun (by
      apply MvPolynomial.algHom_ext; intro a
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ψ, aeval_X, contractEdgePolyHom,
        dite_eq_right a.2] : (contractEdgePolyHom R hxy).comp Ψ = AlgHom.id R _) q) n

private lemma polarizeEdge_adj_self_pair (G : LoopGraph V) {x y : V} (hxy : x ≠ y) :
    (G.polarizeEdge x y).Adj x y :=
  ((G.polarizeEdge x y).adj_iff x y).mpr
    (Or.inl ((G.polarizeEdge_base_adj_iff x y x y).mpr ⟨hxy, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))

/-- Graded `R`-algebra isomorphism
`((G.polarizeEdge x y).EdgeRing R ⧸ ⟨x + y⟩) ≃ₐ[R] (G.contractEdge x y).EdgeRing R`
when `x ≠ y`, `G.Adj x y`, and `y ∉ G.loops`. -/
noncomputable def quotientPolarizeEdgeEquiv (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) (hyloop : y ∉ G.loops) :
    ((G.polarizeEdge x y).EdgeRing R ⧸
        Ideal.span {(G.polarizeEdge x y).edgeRingVar R x +
          (G.polarizeEdge x y).edgeRingVar R y}) ≃ₐ[R]
      (G.contractEdge x y).EdgeRing R :=
  ((G.polarizeEdge x y).quotientContractEdgeEquiv R hxy (G.polarizeEdge_adj_self_pair hxy)).trans
    (Ideal.quotientEquivAlgOfEq R
      (congrArg (fun H ↦ H.edgeIdeal R) (G.contractEdge_polarizeEdge hxy hadj hyloop)))

/-- Evaluation of `quotientPolarizeEdgeEquiv` on a non-removed vertex `v ≠ y`. -/
@[simp]
theorem quotientPolarizeEdgeEquiv_mk_var_of_ne (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y v : V} (hxy : x ≠ y) (hadj : G.Adj x y) (hyloop : y ∉ G.loops) (hv : v ≠ y) :
    G.quotientPolarizeEdgeEquiv R hxy hadj hyloop
        (Ideal.Quotient.mk
          (Ideal.span {(G.polarizeEdge x y).edgeRingVar R x +
            (G.polarizeEdge x y).edgeRingVar R y})
          ((G.polarizeEdge x y).edgeRingVar R v)) =
      (G.contractEdge x y).edgeRingVar R ⟨v, hv⟩ := by
  rw [quotientPolarizeEdgeEquiv, AlgEquiv.trans_apply,
    quotientContractEdgeEquiv_mk_var_of_ne R (G.polarizeEdge x y) hxy _ hv]
  rw [edgeRingVar_def, edgeRingMk_def, edgeRingVar_def, edgeRingMk_def]
  exact Ideal.quotientEquivAlgOfEq_mk R _ _

/-- Evaluation of `quotientPolarizeEdgeEquiv` on the removed vertex `y`. -/
@[simp]
theorem quotientPolarizeEdgeEquiv_mk_var_right (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) (hyloop : y ∉ G.loops) :
    G.quotientPolarizeEdgeEquiv R hxy hadj hyloop
        (Ideal.Quotient.mk
          (Ideal.span {(G.polarizeEdge x y).edgeRingVar R x +
            (G.polarizeEdge x y).edgeRingVar R y})
          ((G.polarizeEdge x y).edgeRingVar R y)) =
      -(G.contractEdge x y).edgeRingVar R ⟨x, hxy⟩ := by
  rw [quotientPolarizeEdgeEquiv, AlgEquiv.trans_apply,
    quotientContractEdgeEquiv_mk_var_right R (G.polarizeEdge x y) hxy _, map_neg]
  congr 1
  rw [edgeRingVar_def, edgeRingMk_def, edgeRingVar_def, edgeRingMk_def]
  exact Ideal.quotientEquivAlgOfEq_mk R _ _

/-- Evaluation of `(quotientPolarizeEdgeEquiv).symm` on a variable `a` of `G.contractEdge x y`. -/
@[simp]
theorem quotientPolarizeEdgeEquiv_symm_var (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) (hyloop : y ∉ G.loops)
    (a : {v : V // v ≠ y}) :
    (G.quotientPolarizeEdgeEquiv R hxy hadj hyloop).symm ((G.contractEdge x y).edgeRingVar R a) =
      Ideal.Quotient.mk
        (Ideal.span {(G.polarizeEdge x y).edgeRingVar R x +
          (G.polarizeEdge x y).edgeRingVar R y})
        ((G.polarizeEdge x y).edgeRingVar R a.1) := by
  apply (G.quotientPolarizeEdgeEquiv R hxy hadj hyloop).injective
  rw [AlgEquiv.apply_symm_apply, quotientPolarizeEdgeEquiv_mk_var_of_ne R G hxy hadj hyloop a.2]

/-- `LoopGraph.quotientPolarizeEdgeEquiv` preserves the standard `ℕ`-grading in every degree `n`. -/
theorem quotientPolarizeEdgeEquiv_map_grade (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) (hadj : G.Adj x y) (hyloop : y ∉ G.loops) (n : ℕ) :
    (TauCeti.GradedAlgebra.quotientPiece ((G.polarizeEdge x y).edgeRingGrading R)
        (Ideal.span {(G.polarizeEdge x y).edgeRingVar R x +
          (G.polarizeEdge x y).edgeRingVar R y}) n).map
      (G.quotientPolarizeEdgeEquiv R hxy hadj hyloop).toLinearMap =
      (G.contractEdge x y).edgeRingGrading R n := by
  have hp_adj := G.polarizeEdge_adj_self_pair hxy
  let e₁ := (G.polarizeEdge x y).quotientContractEdgeEquiv R hxy hp_adj
  let e₂ := Ideal.quotientEquivAlgOfEq R
    (congrArg (fun H ↦ H.edgeIdeal R) (G.contractEdge_polarizeEdge hxy hadj hyloop))
  change (TauCeti.GradedAlgebra.quotientPiece ((G.polarizeEdge x y).edgeRingGrading R) _ n).map
    (e₂.toLinearMap ∘ₗ e₁.toLinearMap) = (G.contractEdge x y).edgeRingGrading R n
  rw [Submodule.map_comp, (G.polarizeEdge x y).quotientContractEdgeEquiv_map_grade R hxy hp_adj n,
    edgeRingGrading_def, edgeRingGrading_def,
    TauCeti.GradedAlgebra.quotientPiece_def, TauCeti.GradedAlgebra.quotientPiece_def,
    ← Submodule.map_comp]
  rfl

/-! #### Multi-edge Contraction along a Disjoint Edge List -/

/-- A list `es` of ordered vertex pairs is a *disjoint edge list* of `G` if every pair `(x, y) ∈ es`
is an edge of `G` and all `2 * es.length` endpoints are pairwise distinct. -/
def IsDisjointEdgeList (G : LoopGraph V) (es : List (V × V)) : Prop :=
  (∀ e ∈ es, G.Adj e.1 e.2) ∧ (es.flatMap fun e ↦ [e.1, e.2]).Nodup

/-- Definitional unfolding of `LoopGraph.IsDisjointEdgeList`. -/
theorem isDisjointEdgeList_def (G : LoopGraph V) (es : List (V × V)) :
    G.IsDisjointEdgeList es =
      ((∀ e ∈ es, G.Adj e.1 e.2) ∧ (es.flatMap fun e ↦ [e.1, e.2]).Nodup) := by
  rfl

/-- Characterization of `LoopGraph.IsDisjointEdgeList`. -/
theorem isDisjointEdgeList_iff (G : LoopGraph V) (es : List (V × V)) :
    G.IsDisjointEdgeList es ↔
      (∀ e ∈ es, G.Adj e.1 e.2) ∧ (es.flatMap fun e ↦ [e.1, e.2]).Nodup := by
  rfl

/-- The empty list is always a disjoint edge list. -/
@[simp]
theorem isDisjointEdgeList_nil (G : LoopGraph V) : G.IsDisjointEdgeList [] := by
  simp [IsDisjointEdgeList]

/-- A singleton `[(x, y)]` is a disjoint edge list iff `G.Adj x y` and `x ≠ y`. -/
@[simp]
theorem isDisjointEdgeList_singleton_iff (G : LoopGraph V) (x y : V) :
    G.IsDisjointEdgeList [(x, y)] ↔ G.Adj x y ∧ x ≠ y := by
  simp [IsDisjointEdgeList]

/-- Characterization of `IsDisjointEdgeList` on `cons`. -/
theorem isDisjointEdgeList_cons_iff (G : LoopGraph V) (x y : V) (rest : List (V × V)) :
    G.IsDisjointEdgeList ((x, y) :: rest) ↔
      G.Adj x y ∧ x ≠ y ∧
        (∀ e ∈ rest, x ≠ e.1 ∧ x ≠ e.2) ∧
        (∀ e ∈ rest, y ≠ e.1 ∧ y ≠ e.2) ∧
        G.IsDisjointEdgeList rest := by
  simp only [IsDisjointEdgeList, List.mem_cons, forall_eq_or_imp, List.flatMap_cons,
    List.cons_append, List.nil_append, List.nodup_cons, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, not_or, not_exists, not_and]
  tauto

/-- In a disjoint edge list, every pair has distinct endpoints. -/
theorem IsDisjointEdgeList.ne {G : LoopGraph V} {es : List (V × V)}
    (hes : G.IsDisjointEdgeList es) {e : V × V} (he : e ∈ es) : e.1 ≠ e.2 := by
  induction es with
  | nil => cases he
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    obtain ⟨_, hxy, _, _, hrest⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
    exact (List.mem_cons.mp he).elim (fun h ↦ h ▸ hxy) (ih hrest)

/-- In a disjoint edge list, no left endpoint `e.1` belongs to `removedVerts es`. -/
theorem IsDisjointEdgeList.fst_notMem_removedVerts {G : LoopGraph V} {es : List (V × V)}
    (hes : G.IsDisjointEdgeList es) {e : V × V} (he : e ∈ es) : e.1 ∉ removedVerts es := by
  induction es with
  | nil => cases he
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    obtain ⟨_, hxy, hx_rest, hy_rest, hrest⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
    rw [mem_removedVerts_iff]
    rintro ⟨e', he', hEq⟩
    rcases List.mem_cons.mp he with rfl | he_rest <;>
      rcases List.mem_cons.mp he' with rfl | he'_rest
    · exact hxy hEq
    · exact (hx_rest e' he'_rest).2 hEq
    · exact (hy_rest e he_rest).1 hEq.symm
    · exact ih hrest he_rest ((mem_removedVerts_iff rest e.1).mpr ⟨e', he'_rest, hEq⟩)

/-- `collapseMap es` fixes every vertex outside `removedVerts es`. -/
theorem collapseMap_eq_self_of_notMem_removedVerts [DecidableEq V] {es : List (V × V)} {v : V}
    (hv : v ∉ removedVerts es) : collapseMap es v = v := by
  induction es with
  | nil => exact collapseMap_nil v
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    have hvy : v ≠ y := fun h ↦ hv ((mem_removedVerts_iff _ _).mpr ⟨(x, y), List.mem_cons_self, h⟩)
    have hv_rest : v ∉ removedVerts rest := fun h ↦ by
      obtain ⟨e, he, hEq⟩ := (mem_removedVerts_iff rest v).mp h
      exact hv ((mem_removedVerts_iff _ _).mpr ⟨e, List.mem_cons_of_mem _ he, hEq⟩)
    rw [collapseMap_cons, ite_eq_right hvy]
    exact ih hv_rest

/-- For a disjoint edge list, `collapseMap es` maps every right endpoint `e.2` to `e.1`. -/
theorem IsDisjointEdgeList.collapseMap_snd [DecidableEq V] {G : LoopGraph V} {es : List (V × V)}
    (hes : G.IsDisjointEdgeList es) {e : V × V} (he : e ∈ es) : collapseMap es e.2 = e.1 := by
  induction es with
  | nil => cases he
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    obtain ⟨_, _, hx_rest, hy_rest, hrest⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
    rcases List.mem_cons.mp he with rfl | he_rest
    · rw [collapseMap_cons, ite_eq_left rfl]
      apply collapseMap_eq_self_of_notMem_removedVerts
      rw [mem_removedVerts_iff]
      rintro ⟨e', he', hEq⟩; exact (hx_rest e' he').2 hEq
    · rw [collapseMap_cons, ite_eq_right (hy_rest e he_rest).2.symm]
      exact ih hrest he_rest

/-- For a disjoint edge list, `collapseMap es v` always lies outside `removedVerts es`. -/
theorem IsDisjointEdgeList.collapseMap_notMem_removedVerts [DecidableEq V] {G : LoopGraph V}
    {es : List (V × V)} (hes : G.IsDisjointEdgeList es) (v : V) :
    collapseMap es v ∉ removedVerts es := by
  by_cases hv : v ∈ removedVerts es
  · obtain ⟨e, he, rfl⟩ := (mem_removedVerts_iff es v).mp hv
    rw [hes.collapseMap_snd he]; exact hes.fst_notMem_removedVerts he
  · rw [collapseMap_eq_self_of_notMem_removedVerts hv]; exact hv

private noncomputable def contractEdgesPolyHom (R : Type*) [CommRing R] [DecidableEq V]
    {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es) :
    MvPolynomial V R →ₐ[R] MvPolynomial {v : V // v ∉ removedVerts es} R := by
  classical
  exact MvPolynomial.aeval fun v : V ↦
    let c : {v : V // v ∉ removedVerts es} :=
      ⟨collapseMap es v, hes.collapseMap_notMem_removedVerts v⟩
    if v ∈ removedVerts es then -(X c : MvPolynomial {v : V // v ∉ removedVerts es} R) else X c

private lemma isHomogeneous_contractEdgesPolyHom {R : Type*} [CommRing R] [DecidableEq V]
    {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    {p : MvPolynomial V R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (contractEdgesPolyHom R hes p).IsHomogeneous n := by
  classical
  rw [contractEdgesPolyHom]
  simpa only [one_mul] using hp.aeval (n := 1) _ fun v ↦ by
    split_ifs
    · exact (MvPolynomial.isHomogeneous_X R _).neg
    · exact MvPolynomial.isHomogeneous_X R _

private lemma contractEdges_phi_ker {R : Type*} [CommRing R] [DecidableEq V]
    (G : LoopGraph V) {es : List (V × V)} (hes : G.IsDisjointEdgeList es) :
    ∀ p ∈ G.edgeIdeal R,
      ((G.contractEdges es).edgeRingMk R).comp (contractEdgesPolyHom R hes) p = 0 := by
  classical
  let G' := G.contractEdges es
  let φ := (G'.edgeRingMk R).comp (contractEdgesPolyHom R hes)
  have hle : G.edgeIdeal R ≤ RingHom.ker φ.toRingHom := by
    rw [G.edgeIdeal_eq_span_adj R, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change φ (X u * X v) = 0
    rw [map_mul]
    have hmul0 : G'.edgeRingVar R ⟨collapseMap es u, hes.collapseMap_notMem_removedVerts u⟩ *
        G'.edgeRingVar R ⟨collapseMap es v, hes.collapseMap_notMem_removedVerts v⟩ = 0 :=
      G'.edgeRingVar_mul_eq_zero ((G.contractEdges_adj_iff es _ _).mpr ⟨u, v, huv, rfl, rfl⟩)
    simp only [φ, contractEdgesPolyHom, AlgHom.comp_apply, aeval_X]
    split_ifs <;> simp only [map_neg, neg_mul, mul_neg, ← edgeRingVar_def, hmul0, neg_zero]
  exact fun p hp ↦ hle hp

private noncomputable def contractEdgesFwd (R : Type*) [CommRing R] [DecidableEq V]
    (G : LoopGraph V) {es : List (V × V)} (hes : G.IsDisjointEdgeList es) :
    (G.EdgeRing R ⧸ Ideal.ofList (es.map fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2)) →ₐ[R]
      (G.contractEdges es).EdgeRing R := by
  classical
  let G' := G.contractEdges es
  let J : Ideal (G.EdgeRing R) :=
    Ideal.ofList (es.map fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2)
  let φ : MvPolynomial V R →ₐ[R] G'.EdgeRing R :=
    (G'.edgeRingMk R).comp (contractEdgesPolyHom R hes)
  let φ₁ : G.EdgeRing R →ₐ[R] G'.EdgeRing R :=
    Ideal.Quotient.liftₐ (G.edgeIdeal R) φ (G.contractEdges_phi_ker hes)
  have hφ₁_var : ∀ v : V, φ₁ (G.edgeRingVar R v) = φ (X v) := fun v ↦ by
    rw [edgeRingVar_def, edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]
    exact liftₐ_mk (G.edgeIdeal R) φ (G.contractEdges_phi_ker hes) (X v)
  have hle : J ≤ RingHom.ker φ₁.toRingHom := by
    change Ideal.span {x | x ∈ es.map fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2} ≤ _
    rw [Ideal.span_le]
    rintro _ hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change φ₁ (G.edgeRingVar R e.1 + G.edgeRingVar R e.2) = 0
    rw [map_add, hφ₁_var, hφ₁_var]
    have h1 : e.1 ∉ removedVerts es := hes.fst_notMem_removedVerts he
    have h2 : e.2 ∈ removedVerts es := (mem_removedVerts_iff es e.2).mpr ⟨e, he, rfl⟩
    have hceq : (⟨collapseMap es e.2, hes.collapseMap_notMem_removedVerts e.2⟩ :
          {v : V // v ∉ removedVerts es}) =
        ⟨collapseMap es e.1, hes.collapseMap_notMem_removedVerts e.1⟩ :=
      Subtype.ext (by
        change collapseMap es e.2 = collapseMap es e.1
        rw [hes.collapseMap_snd he, collapseMap_eq_self_of_notMem_removedVerts h1])
    simp only [φ, contractEdgesPolyHom, AlgHom.comp_apply, aeval_X, ite_eq_right h1, ite_eq_left h2,
      map_neg, hceq, add_neg_cancel]
  exact Ideal.Quotient.liftₐ J φ₁ (fun z hz ↦ RingHom.mem_ker.mp (hle hz))

private lemma contractEdges_mk_collapse (R : Type*) [CommRing R] [DecidableEq V]
    (G : LoopGraph V) {es : List (V × V)} (hes : G.IsDisjointEdgeList es) (v : V)
    [Decidable (v ∈ removedVerts es)] :
    let J : Ideal (G.EdgeRing R) :=
      Ideal.ofList (es.map fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2)
    Ideal.Quotient.mk J (G.edgeRingVar R (collapseMap es v)) =
      if v ∈ removedVerts es then -Ideal.Quotient.mk J (G.edgeRingVar R v)
      else Ideal.Quotient.mk J (G.edgeRingVar R v) := by
  intro J
  by_cases hv : v ∈ removedVerts es
  · rw [ite_eq_left hv]
    obtain ⟨e, he, rfl⟩ := (mem_removedVerts_iff es v).mp hv
    rw [hes.collapseMap_snd he]
    exact eq_neg_of_add_eq_zero_left <| by
      rw [← map_add]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (List.mem_map.mpr ⟨e, he, rfl⟩))
  · rw [ite_eq_right hv, collapseMap_eq_self_of_notMem_removedVerts hv]

private noncomputable def contractEdgesBwd (R : Type*) [CommRing R] [DecidableEq V]
    (G : LoopGraph V) {es : List (V × V)} (hes : G.IsDisjointEdgeList es) :
    (G.contractEdges es).EdgeRing R →ₐ[R]
      (G.EdgeRing R ⧸ Ideal.ofList (es.map fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2)) := by
  classical
  let G' := G.contractEdges es
  let J : Ideal (G.EdgeRing R) :=
    Ideal.ofList (es.map fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2)
  let ψ : MvPolynomial {v : V // v ∉ removedVerts es} R →ₐ[R] G.EdgeRing R ⧸ J :=
    ((Ideal.Quotient.mkₐ R J).comp (G.edgeRingMk R)).comp
      (MvPolynomial.aeval fun a : {v : V // v ∉ removedVerts es} ↦ (X a.1 : MvPolynomial V R))
  have hψ_X : ∀ a : {v : V // v ∉ removedVerts es},
      ψ (X a) = Ideal.Quotient.mk J (G.edgeRingVar R a.1) := fun a ↦ by
    simp only [ψ, AlgHom.comp_apply, aeval_X, ← edgeRingVar_def, Ideal.Quotient.mkₐ_eq_mk]
  refine Ideal.Quotient.liftₐ (G'.edgeIdeal R) ψ ?_
  have hle : G'.edgeIdeal R ≤ RingHom.ker ψ.toRingHom := by
    rw [G'.edgeIdeal_eq_span_adj R, Ideal.span_le]
    rintro _ ⟨a, b, hab, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change ψ (X a * X b) = 0
    rw [map_mul, hψ_X, hψ_X]
    obtain ⟨u, v, huv, hu, hv⟩ := (G.contractEdges_adj_iff es a b).mp hab
    have hmul0 : Ideal.Quotient.mk J (G.edgeRingVar R u) *
        Ideal.Quotient.mk J (G.edgeRingVar R v) = 0 := by
      rw [← map_mul, G.edgeRingVar_mul_eq_zero huv, map_zero]
    have h1 := G.contractEdges_mk_collapse R hes u
    have h2 := G.contractEdges_mk_collapse R hes v
    dsimp only at h1 h2
    rw [← hu, ← hv, h1, h2]
    by_cases hu' : u ∈ removedVerts es <;> by_cases hv' : v ∈ removedVerts es
    · rw [ite_eq_left hu', ite_eq_left hv', neg_mul_neg, hmul0]
    · rw [ite_eq_left hu', ite_eq_right hv', neg_mul, hmul0, neg_zero]
    · rw [ite_eq_right hu', ite_eq_left hv', mul_neg, hmul0, neg_zero]
    · rw [ite_eq_right hu', ite_eq_right hv', hmul0]
  exact fun q hq ↦ RingHom.mem_ker.mp (hle hq)

private lemma contractEdgesFwd_mk (R : Type*) [CommRing R] [DecidableEq V]
    (G : LoopGraph V) {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (p : MvPolynomial V R) :
    G.contractEdgesFwd R hes
        (Ideal.Quotient.mk
          (Ideal.ofList (es.map fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2))
          (G.edgeRingMk R p)) =
      (G.contractEdges es).edgeRingMk R (contractEdgesPolyHom R hes p) := by
  rw [contractEdgesFwd, liftₐ_mk]
  conv_lhs => arg 2; rw [edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]
  rw [liftₐ_mk]
  rfl

private lemma contractEdgesBwd_var (R : Type*) [CommRing R] [DecidableEq V]
    (G : LoopGraph V) {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (a : {v : V // v ∉ removedVerts es}) :
    G.contractEdgesBwd R hes ((G.contractEdges es).edgeRingVar R a) =
      Ideal.Quotient.mk
        (Ideal.ofList (es.map fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2))
        (G.edgeRingVar R a.1) := by
  rw [contractEdgesBwd]
  conv_lhs => arg 2; rw [edgeRingVar_def, edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]
  rw [liftₐ_mk]
  simp only [AlgHom.comp_apply, aeval_X, ← edgeRingVar_def, Ideal.Quotient.mkₐ_eq_mk]

/-- Graded `R`-algebra isomorphism between `G.EdgeRing R ⧸ Ideal.ofList (es.map ...)` and
`(G.contractEdges es).EdgeRing R` for any disjoint edge list `es` of `G`. -/
noncomputable def quotientContractEdgesEquiv (R : Type*) [CommRing R] [DecidableEq V]
    (G : LoopGraph V) {es : List (V × V)} (hes : G.IsDisjointEdgeList es) :
    (G.EdgeRing R ⧸ Ideal.ofList (es.map fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2)) ≃ₐ[R]
      (G.contractEdges es).EdgeRing R := by
  classical
  refine AlgEquiv.ofAlgHom (G.contractEdgesFwd R hes) (G.contractEdgesBwd R hes) ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ← edgeRingMk_def, ← edgeRingVar_def]
    rw [contractEdgesBwd_var, edgeRingVar_def R G a.1, contractEdgesFwd_mk]
    simp only [contractEdgesPolyHom, aeval_X, ite_eq_right a.2, ← edgeRingVar_def]
    congr 1
    exact Subtype.ext (collapseMap_eq_self_of_notMem_removedVerts a.2)
  · apply Ideal.Quotient.algHom_ext
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk, ← edgeRingMk_def]
    rw [contractEdgesFwd_mk]
    simp only [contractEdgesPolyHom, aeval_X]
    by_cases hv : v ∈ removedVerts es
    · rw [ite_eq_left hv, map_neg, ← edgeRingVar_def, map_neg, contractEdgesBwd_var]
      change -Ideal.Quotient.mk _ (G.edgeRingVar R (collapseMap es v)) = _
      rw [G.contractEdges_mk_collapse R hes v, ite_eq_left hv, neg_neg, edgeRingVar_def R G v]
    · rw [ite_eq_right hv, ← edgeRingVar_def, contractEdgesBwd_var]
      change Ideal.Quotient.mk _ (G.edgeRingVar R (collapseMap es v)) = _
      rw [collapseMap_eq_self_of_notMem_removedVerts hv, edgeRingVar_def R G v]

/-- Evaluation of `quotientContractEdgesEquiv` on a non-removed vertex `v ∉ removedVerts es`. -/
@[simp]
theorem quotientContractEdgesEquiv_mk_var_of_notMem (R : Type*) [CommRing R] [DecidableEq V]
    (G : LoopGraph V) {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    {v : V} (hv : v ∉ removedVerts es) :
    G.quotientContractEdgesEquiv R hes
        (Ideal.Quotient.mk
          (Ideal.ofList (es.map fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2))
          (G.edgeRingVar R v)) =
      (G.contractEdges es).edgeRingVar R ⟨v, hv⟩ := by
  classical
  rw [quotientContractEdgesEquiv, AlgEquiv.ofAlgHom_apply]
  conv_lhs => arg 2; arg 2; rw [edgeRingVar_def]
  rw [contractEdgesFwd_mk]
  simp only [contractEdgesPolyHom, aeval_X, ite_eq_right hv, ← edgeRingVar_def]
  congr 1
  exact Subtype.ext (collapseMap_eq_self_of_notMem_removedVerts hv)

/-- Evaluation of `quotientContractEdgesEquiv` on a removed endpoint `e.2` (`e ∈ es`). -/
@[simp]
theorem quotientContractEdgesEquiv_mk_var_of_mem (R : Type*) [CommRing R] [DecidableEq V]
    (G : LoopGraph V) {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    {e : V × V} (he : e ∈ es) :
    G.quotientContractEdgesEquiv R hes
        (Ideal.Quotient.mk
          (Ideal.ofList (es.map fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2))
          (G.edgeRingVar R e.2)) =
      -(G.contractEdges es).edgeRingVar R ⟨e.1, hes.fst_notMem_removedVerts he⟩ := by
  classical
  rw [quotientContractEdgesEquiv, AlgEquiv.ofAlgHom_apply]
  conv_lhs => arg 2; arg 2; rw [edgeRingVar_def]
  rw [contractEdgesFwd_mk]
  have h2 : e.2 ∈ removedVerts es := (mem_removedVerts_iff es e.2).mpr ⟨e, he, rfl⟩
  simp only [contractEdgesPolyHom, aeval_X, ite_eq_left h2, map_neg, ← edgeRingVar_def]
  congr 2
  exact Subtype.ext (hes.collapseMap_snd he)

/-- Evaluation of `(quotientContractEdgesEquiv).symm` on a variable `a` of `G.contractEdges es`. -/
@[simp]
theorem quotientContractEdgesEquiv_symm_var (R : Type*) [CommRing R] [DecidableEq V]
    (G : LoopGraph V) {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (a : {v : V // v ∉ removedVerts es}) :
    (G.quotientContractEdgesEquiv R hes).symm ((G.contractEdges es).edgeRingVar R a) =
      Ideal.Quotient.mk
        (Ideal.ofList (es.map fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2))
        (G.edgeRingVar R a.1) := by
  apply (G.quotientContractEdgesEquiv R hes).injective
  rw [AlgEquiv.apply_symm_apply, quotientContractEdgesEquiv_mk_var_of_notMem R G hes a.2]

/-- `LoopGraph.quotientContractEdgesEquiv` preserves the standard `ℕ`-grading in every degree `n`.
-/
theorem quotientContractEdgesEquiv_map_grade (R : Type*) [CommRing R] [DecidableEq V]
    (G : LoopGraph V) {es : List (V × V)} (hes : G.IsDisjointEdgeList es) (n : ℕ) :
    ∀ z : (G.contractEdges es).EdgeRing R,
      z ∈ (G.contractEdges es).edgeRingGrading R n ↔
        ∃ w ∈ TauCeti.GradedAlgebra.quotientPiece (G.edgeRingGrading R)
          (Ideal.ofList (es.map fun e : V × V ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2)) n,
          G.quotientContractEdgesEquiv R hes w = z := by
  classical
  let J : Ideal (G.EdgeRing R) :=
    Ideal.ofList (es.map fun e : V × V ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2)
  let Ψ : MvPolynomial {v : V // v ∉ removedVerts es} R →ₐ[R] MvPolynomial V R :=
    MvPolynomial.aeval fun a : {v : V // v ∉ removedVerts es} ↦ (X a.1 : MvPolynomial V R)
  have hcomp : ∀ q : MvPolynomial {v : V // v ∉ removedVerts es} R,
      contractEdgesPolyHom R hes (Ψ q) = q := by
    have hcomp' : (contractEdgesPolyHom R hes).comp Ψ = AlgHom.id R _ := by
      apply MvPolynomial.algHom_ext
      intro a
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ψ, aeval_X, contractEdgesPolyHom,
        ite_eq_right a.2]
      congr 1
      exact Subtype.ext (collapseMap_eq_self_of_notMem_removedVerts a.2)
    intro q
    exact AlgHom.congr_fun hcomp' q
  have hact : ∀ p : MvPolynomial V R,
      G.quotientContractEdgesEquiv R hes (Ideal.Quotient.mk J (G.edgeRingMk R p)) =
        (G.contractEdges es).edgeRingMk R (contractEdgesPolyHom R hes p) := fun p ↦ by
    rw [quotientContractEdgesEquiv, AlgEquiv.ofAlgHom_apply]
    exact G.contractEdgesFwd_mk R hes p
  intro z
  constructor
  · intro hz
    rw [edgeRingGrading_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    refine ⟨Ideal.Quotient.mk J (G.edgeRingMk R (Ψ q)), ?_, ?_⟩
    · rw [TauCeti.GradedAlgebra.mem_quotientPiece_iff]
      refine ⟨G.edgeRingMk R (Ψ q), ?_, rfl⟩
      rw [edgeRingGrading_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff]
      refine ⟨Ψ q, ?_, by rw [edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]⟩
      rw [MvPolynomial.mem_homogeneousSubmodule]
      simpa only [Ψ, one_mul] using hq.aeval (n := 1) _ fun a ↦ MvPolynomial.isHomogeneous_X R a.1
    · rw [hact, hcomp q, edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]
  · rintro ⟨w, hw, rfl⟩
    rw [TauCeti.GradedAlgebra.mem_quotientPiece_iff] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [edgeRingGrading_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    have hmk : Ideal.Quotient.mk (G.edgeIdeal R) p = G.edgeRingMk R p := by
      rw [edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]
    rw [hmk, hact, edgeRingGrading_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff]
    exact ⟨contractEdgesPolyHom R hes p, isHomogeneous_contractEdgesPolyHom hes hp,
      by rw [edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]⟩

/-- The `R`-linear equivalence induced by `quotientContractEdgesEquiv` on each graded piece `n`. -/
noncomputable def quotientContractEdgesGradeEquiv (R : Type*) [CommRing R] [DecidableEq V]
    (G : LoopGraph V) {es : List (V × V)} (hes : G.IsDisjointEdgeList es) (n : ℕ) :
    TauCeti.GradedAlgebra.quotientPiece (G.edgeRingGrading R)
        (Ideal.ofList (es.map fun e : V × V ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2)) n ≃ₗ[R]
      (G.contractEdges es).edgeRingGrading R n :=
  let f : TauCeti.GradedAlgebra.quotientPiece (G.edgeRingGrading R)
        (Ideal.ofList (es.map fun e : V × V ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2)) n →ₗ[R]
      (G.contractEdges es).edgeRingGrading R n :=
    { toFun := fun w ↦
        ⟨G.quotientContractEdgesEquiv R hes w.1,
          (G.quotientContractEdgesEquiv_map_grade R hes n _).mpr ⟨w.1, w.2, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (map_add (G.quotientContractEdgesEquiv R hes) a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (map_smul (G.quotientContractEdgesEquiv R hes) r a.1) }
  LinearEquiv.ofBijective f
    ⟨fun a b h ↦ Subtype.ext ((G.quotientContractEdgesEquiv R hes).injective
        (congrArg Subtype.val h)),
     fun z ↦ by
       obtain ⟨w, hw, hzw⟩ := (G.quotientContractEdgesEquiv_map_grade R hes n z.1).mp z.2
       exact ⟨⟨w, hw⟩, Subtype.ext hzw⟩⟩

end ContractionQuotients

end LoopGraph

end Papers.arxiv_2412_10335
