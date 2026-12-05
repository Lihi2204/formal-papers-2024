module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, "Solution to an open problem on
   Laplacian ratio", arXiv:2402.15669, https://arxiv.org/abs/2402.15669. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15669.PermanentExpansions

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching Expansion and Vertex/Edge Deletion Formulas for Laplacian Permanents

Formalizes the matching expansion of Laplacian principal minors on forests, the pendant-vertex
deletion recurrence (Lemma 2.3), the edge-deletion expansion (Lemma 2.5), and their consequences
for leaf-attachment and bridge-grafting trees in T. Wu, X. Dong, H.-J. Lai, and X. Zeng,
*Solution to an open problem on Laplacian ratio* (`arXiv:2402.15669v1`, CC BY 4.0).

## Main declarations

* `IsAcyclic.lapMinorPerm_eq_sum_matchings`: matching expansion of `per L_S(G)` on any acyclic
  graph `G`.
* `permanent_lapMatrix_eq_of_isLeaf`, `permanent_lapMatrix_attachLeaves`: pendant-vertex
  deletion recurrence (Lemma 2.3) and iterated leaf-attachment formula.
* `permanent_lapMatrix_eq_deleteEdges`, `permanent_lapMatrix_graftTree`: edge-deletion
  expansion (Lemma 2.5) and bridge-grafting permanent product formula.

## Source correspondence

* Section 2 (`lines 162-167`): `permanent_lapMatrix_eq_of_isLeaf` (Lemma 2.3).
* Section 2 (`lines 201-207`): `permanent_lapMatrix_eq_deleteEdges` (Lemma 2.5).
* Section 2 (`lines 366-386`): `permanent_lapMatrix_graftTree`, `permanent_lapMatrix_attachLeaves`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_15669

open SimpleGraph Matrix Finset Equiv

/-! ### 1. Matching Expansion of Acyclic Laplacian Minors -/

section AcyclicMatchings

variable {V R : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Matching expansion of `lapMinorPerm R G S` on an acyclic graph `G`:
`per L_S(G) = ∑_{μ ∈ matchingFinsets G, Disjoint V(μ) S} ∏_{x ∉ S ∪ V(μ)} d_G(x)`. -/
theorem IsAcyclic.lapMinorPerm_eq_sum_matchings [CommRing R] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (S : Set V)
    [DecidablePred fun μ : Finset (Sym2 V) ↦ Disjoint (⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)) S]
    [∀ μ : Finset (Sym2 V), DecidablePred (· ∉ S ∪ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V))] :
    lapMinorPerm R G S =
      ∑ μ ∈ G.matchingFinsets.filter
          (fun μ ↦ Disjoint (⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)) S),
        ∏ x : {x : V // x ∉ S ∪ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)},
          (G.degree x.1 : R) := by
  classical
  suffices h : ∀ k : ℕ, ∀ S : Set V,
      (Finset.univ.filter fun x : V ↦ x ∉ S).card = k →
      lapMinorPerm R G S =
        ∑ μ ∈ G.matchingFinsets.filter
            (fun μ ↦ Disjoint (⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)) S),
          ∏ x : {x : V // x ∉ S ∪ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)},
            (G.degree x.1 : R) by
    convert h _ S rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hk
    by_cases hfull : ∀ x : V, x ∈ S
    · have hSu : S = Set.univ := Set.eq_univ_of_forall hfull
      subst hSu
      rw [lapMinorPerm_univ]
      have hfilt : (G.matchingFinsets.filter fun μ ↦
          Disjoint (⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)) Set.univ) = {∅} := by
        ext μ
        simp only [Finset.mem_filter, mem_matchingFinsets, Set.disjoint_iff_inter_eq_empty,
          Set.inter_univ, Finset.mem_singleton]
        refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with | _ u v =>
        have hmem : u ∈ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V) :=
          Set.mem_iUnion₂.mpr ⟨s(u, v), he, Sym2.mem_mk_left u v⟩
        exact Set.eq_empty_iff_forall_notMem.mp h.2 u hmem
      rw [hfilt, Finset.sum_singleton]
      have hemp : IsEmpty
          {x : V // x ∉ Set.univ ∪ ⋃ (e : Sym2 V) (_ : e ∈ (∅ : Finset (Sym2 V))), (e : Set V)} :=
        ⟨fun x ↦ x.2 (Or.inl (Set.mem_univ x.1))⟩
      exact (Finset.prod_eq_one fun x _ ↦ False.elim (x.2 (Or.inl (Set.mem_univ x.1)))).symm
    · push Not at hfull
      obtain ⟨v, hv⟩ := hfull
      have hcard_lt1 : (Finset.univ.filter fun x : V ↦ x ∉ insert v S).card < k := by
        rw [← hk]
        refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff, not_or]
            at hx ⊢
          exact hx.2
        · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩); simp at this
      rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum hG (R := R) S hv,
        ih _ hcard_lt1 (insert v S) (by convert rfl)]
      let M₀ := G.matchingFinsets.filter fun μ ↦
        Disjoint (⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)) S
      let M_uncov := M₀.filter fun μ ↦ v ∉ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)
      let M_cov := M₀.filter fun μ ↦ v ∈ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)
      have hcov_eq : M_cov = M₀.filter fun μ ↦
          ¬ (v ∉ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)) := by
        ext μ; simp [M_cov]
      have hsplit :
          (∑ μ ∈ M₀, ∏ x : {x : V // x ∉ S ∪ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)},
            (G.degree x.1 : R)) =
          (∑ μ ∈ M_uncov, ∏ x : {x : V // x ∉ S ∪ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)},
            (G.degree x.1 : R)) +
          (∑ μ ∈ M_cov, ∏ x : {x : V // x ∉ S ∪ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)},
            (G.degree x.1 : R)) := by
        rw [hcov_eq]
        exact (Finset.sum_filter_add_sum_filter_not M₀
          (fun μ ↦ v ∉ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)) _).symm
      rw [hsplit]
      congr 1
      · have hM_uncov : M_uncov = G.matchingFinsets.filter fun μ ↦
            Disjoint (⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)) (insert v S) := by
          ext μ
          simp only [M_uncov, M₀, Finset.mem_filter, Set.disjoint_insert_right]
          tauto
        rw [hM_uncov, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        have hdisj_ins : Disjoint (⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)) (insert v S) :=
          (Finset.mem_filter.mp hμ).2
        have hv_not : v ∉ S ∪ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V) := by
          rintro (h1 | h2)
          · exact hv h1
          · exact Set.disjoint_left.mp hdisj_ins h2 (Set.mem_insert v S)
        let v_sub : {x : V // x ∉ S ∪ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)} := ⟨v, hv_not⟩
        let e_sub :
            {x : {x : V // x ∉ S ∪ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)} // x ≠ v_sub} ≃
            {x : V // x ∉ insert v S ∪ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)} :=
          { toFun := fun x ↦ ⟨x.1.1, by
              simp only [Set.mem_union, Set.mem_insert_iff, not_or] at x ⊢
              exact ⟨⟨fun h ↦ x.2 (Subtype.ext h), fun h ↦ x.1.2 (Or.inl h)⟩,
                fun h ↦ x.1.2 (Or.inr h)⟩⟩
            invFun := fun x ↦ ⟨⟨x.1, by
              have hx := x.2
              simp only [Set.mem_union, Set.mem_insert_iff, not_or] at hx ⊢
              exact ⟨hx.1.2, hx.2⟩⟩,
              fun h ↦ x.2 (Or.inl (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h))))⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v_sub)]
        congr 1
        refine Finset.prod_bij
          (fun x _ ↦ (⟨x.1, by
            have hx := x.2
            simp only [Set.mem_union, Set.mem_insert_iff, not_or] at hx ⊢
            exact ⟨hx.1.2, hx.2⟩⟩ :
            {x : V // x ∉ S ∪ ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)}))
          (fun x _ ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ x.2 (Or.inl (Set.mem_insert_iff.mpr
              (Or.inl (congrArg Subtype.val h)))), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun y hy ↦ by
            have hyne : y ≠ v_sub := (Finset.mem_erase.mp hy).1
            have hy2 := y.2
            simp only [Set.mem_union, not_or] at hy2
            refine ⟨⟨y.1, by
              simp only [Set.mem_union, Set.mem_insert_iff, not_or]
              exact ⟨⟨fun h ↦ hyne (Subtype.ext h), hy2.1⟩, hy2.2⟩⟩,
              by convert Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun _ _ ↦ rfl)
      · let N_S := (G.neighborFinset v).filter (fun u ↦ u ∉ S)
        have hstep_u : ∀ u ∈ N_S,
            lapMinorPerm R G (insert u (insert v S)) =
              ∑ μ ∈ G.matchingFinsets.filter (fun μ ↦
                Disjoint (⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)) (insert u (insert v S))),
                ∏ x : {x : V // x ∉ insert u (insert v S) ∪
                    ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)},
                  (G.degree x.1 : R) := by
          intro u hu
          have hcard_lt2 : (Finset.univ.filter fun x : V ↦ x ∉ insert u (insert v S)).card < k := by
            rw [← hk]
            refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff, not_or]
                at hx ⊢
              exact hx.2.2
            · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩); simp at this
          convert ih _ hcard_lt2 (insert u (insert v S)) (by convert rfl)
        rw [Finset.sum_congr rfl hstep_u]
        let CovPair := Sigma fun u : {u : V // u ∈ N_S} ↦
          {μ' : Finset (Sym2 V) // μ' ∈ G.matchingFinsets.filter fun μ' ↦
            Disjoint (⋃ (e : Sym2 V) (_ : e ∈ μ'), (e : Set V)) (insert u.1 (insert v S))}
        let toCov : CovPair → Finset (Sym2 V) := fun p ↦ insert s(v, p.1.1) p.2.1
        have htoCov_mem : ∀ p : CovPair, toCov p ∈ M_cov := by
          intro p
          have huN := Finset.mem_filter.mp p.1.2
          have hadj : G.Adj v p.1.1 := (mem_neighborFinset G v _).mp huN.1
          have hμ' := Finset.mem_filter.mp p.2.2
          have hmatch' : G.IsMatchingSet (p.2.1 : Set (Sym2 V)) := by
            have hm := hμ'.1
            rwa [mem_matchingFinsets] at hm
          have hdisj' := hμ'.2
          have hv_not : v ∉ ⋃ (e : Sym2 V) (_ : e ∈ p.2.1), (e : Set V) :=
            fun h ↦ Set.disjoint_left.mp hdisj' h (Set.mem_insert_of_mem _ (Set.mem_insert v S))
          have hu_not : p.1.1 ∉ ⋃ (e : Sym2 V) (_ : e ∈ p.2.1), (e : Set V) :=
            fun h ↦ Set.disjoint_left.mp hdisj' h (Set.mem_insert p.1.1 _)
          simp only [M_cov, M₀, Finset.mem_filter, mem_matchingFinsets, toCov]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [Finset.coe_insert, Set.insert_subset_iff]
            exact ⟨hadj, hmatch'.1⟩
          · rw [Finset.coe_insert]
            intro a ha b hb hab
            rw [Set.mem_insert_iff] at ha hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · exact absurd rfl hab
            · rw [Set.disjoint_left]
              intro x hx1 hx2
              change x ∈ s(v, p.1.1) at hx1
              rw [Sym2.mem_iff] at hx1
              rcases hx1 with rfl | rfl
              · exact hv_not (Set.mem_iUnion₂.mpr ⟨b, hb, hx2⟩)
              · exact hu_not (Set.mem_iUnion₂.mpr ⟨b, hb, hx2⟩)
            · rw [Set.disjoint_left]
              intro x hx1 hx2
              change x ∈ s(v, p.1.1) at hx2
              rw [Sym2.mem_iff] at hx2
              rcases hx2 with rfl | rfl
              · exact hv_not (Set.mem_iUnion₂.mpr ⟨a, ha, hx1⟩)
              · exact hu_not (Set.mem_iUnion₂.mpr ⟨a, ha, hx1⟩)
            · exact hmatch'.2 ha hb hab
          · rw [Set.disjoint_left]
            intro x hx hxS
            obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
            rw [Finset.mem_insert] at he
            rcases he with rfl | he
            · change x ∈ s(v, p.1.1) at hxe
              rw [Sym2.mem_iff] at hxe
              rcases hxe with rfl | rfl
              · exact hv hxS
              · exact huN.2 hxS
            · exact Set.disjoint_left.mp hdisj' (Set.mem_iUnion₂.mpr ⟨e, he, hxe⟩)
                (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hxS))
          · exact Set.mem_iUnion₂.mpr
              ⟨s(v, p.1.1), Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩
        rw [← Finset.sum_coe_sort N_S]
        have hsigma : (∑ u : {u : V // u ∈ N_S},
            ∑ μ ∈ G.matchingFinsets.filter (fun μ ↦
              Disjoint (⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)) (insert u.1 (insert v S))),
              ∏ x : {x : V // x ∉ insert u.1 (insert v S) ∪
                  ⋃ (e : Sym2 V) (_ : e ∈ μ), (e : Set V)},
                (G.degree x.1 : R)) =
            ∑ p : CovPair,
              ∏ x : {x : V // x ∉ S ∪ ⋃ (e : Sym2 V) (_ : e ∈ toCov p), (e : Set V)},
                (G.degree x.1 : R) := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_coe_sort]
          refine Finset.sum_congr rfl fun μ' _ ↦ ?_
          let eV :
              {x : V // x ∉ insert u.1 (insert v S) ∪ ⋃ (e : Sym2 V) (_ : e ∈ μ'.1), (e : Set V)} ≃
              {x : V // x ∉ S ∪ ⋃ (e : Sym2 V) (_ : e ∈ toCov ⟨u, μ'⟩), (e : Set V)} :=
            { toFun := fun x ↦ ⟨x.1, by
                have hx := x.2
                simp only [toCov, Set.mem_union, Set.mem_insert_iff, Set.mem_iUnion,
                  Finset.mem_insert, exists_prop, not_or, not_exists, not_and] at hx ⊢
                refine ⟨hx.1.2.2, fun e he hxe ↦ ?_⟩
                rcases he with rfl | he
                · rcases Sym2.mem_iff.mp hxe with hxv | hxu
                  · exact hx.1.2.1 hxv
                  · exact hx.1.1 hxu
                · exact hx.2 e he hxe⟩
              invFun := fun x ↦ ⟨x.1, by
                have hx := x.2
                simp only [toCov, Set.mem_union, Set.mem_insert_iff, Set.mem_iUnion,
                  Finset.mem_insert, exists_prop, not_or, not_exists, not_and] at hx ⊢
                refine ⟨⟨fun h ↦ hx.2 s(v, u.1) (Or.inl rfl)
                    (by rw [h]; exact Sym2.mem_mk_right v u.1),
                  fun h ↦ hx.2 s(v, u.1) (Or.inl rfl)
                    (by rw [h]; exact Sym2.mem_mk_left v u.1),
                  hx.1⟩, fun e he hxe ↦ hx.2 e (Or.inr he) hxe⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          exact Fintype.prod_equiv eV _ _ (fun _ ↦ rfl)
        rw [hsigma]
        refine Finset.sum_bij (fun p _ ↦ toCov p) (fun p _ ↦ htoCov_mem p) ?_ ?_ (fun _ _ ↦ rfl)
        · intro p₁ _ p₂ _ heq
          have huN1 := Finset.mem_filter.mp p₁.1.2
          have huN2 := Finset.mem_filter.mp p₂.1.2
          have hμ'1 := Finset.mem_filter.mp p₁.2.2
          have hμ'2 := Finset.mem_filter.mp p₂.2.2
          have hmem1 : s(v, p₁.1.1) ∈ toCov p₂ := by
            rw [← heq]; exact Finset.mem_insert_self _ _
          simp only [toCov, Finset.mem_insert] at hmem1
          have hu_eq : p₁.1.1 = p₂.1.1 := by
            rcases hmem1 with h1 | h1
            · rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h (G.ne_of_adj ((mem_neighborFinset G v _).mp huN2.1))
            · exfalso
              have hv_in : v ∈ ⋃ (e : Sym2 V) (_ : e ∈ p₂.2.1), (e : Set V) :=
                Set.mem_iUnion₂.mpr ⟨s(v, p₁.1.1), h1, Sym2.mem_mk_left _ _⟩
              exact Set.disjoint_left.mp hμ'2.2 hv_in
                (Set.mem_insert_of_mem _ (Set.mem_insert v S))
          have hu_sub : p₁.1 = p₂.1 := Subtype.ext hu_eq
          have hnot1 : s(v, p₁.1.1) ∉ p₁.2.1 := fun h ↦
            Set.disjoint_left.mp hμ'1.2
              (Set.mem_iUnion₂.mpr ⟨s(v, p₁.1.1), h, Sym2.mem_mk_left _ _⟩)
              (Set.mem_insert_of_mem _ (Set.mem_insert v S))
          have hnot2 : s(v, p₂.1.1) ∉ p₂.2.1 := fun h ↦
            Set.disjoint_left.mp hμ'2.2
              (Set.mem_iUnion₂.mpr ⟨s(v, p₂.1.1), h, Sym2.mem_mk_left _ _⟩)
              (Set.mem_insert_of_mem _ (Set.mem_insert v S))
          have hμ_eq : p₁.2.1 = p₂.2.1 := by
            have h1 : (toCov p₁).erase s(v, p₁.1.1) = (toCov p₂).erase s(v, p₂.1.1) := by
              rw [heq, hu_eq]
            simp only [toCov, Finset.erase_insert hnot1, Finset.erase_insert hnot2] at h1
            exact h1
          rcases p₁ with ⟨u₁, μ₁⟩
          rcases p₂ with ⟨u₂, μ₂⟩
          dsimp only at hu_sub hμ_eq
          subst hu_sub
          exact congrArg (Sigma.mk u₁) (Subtype.ext hμ_eq)
        · intro μ hμ
          simp only [M_cov, M₀, Finset.mem_filter, mem_matchingFinsets] at hμ
          obtain ⟨⟨hmatch, hdisj⟩, hv_cov⟩ := hμ
          rcases Set.mem_iUnion₂.mp hv_cov with ⟨e, he, hve⟩
          induction e using Sym2.ind with | _ a b =>
          have hadj_ab : G.Adj a b := hmatch.1 (Finset.mem_coe.mpr he)
          have hex_u : ∃ u : V, u ∈ N_S ∧ s(a, b) = s(v, u) := by
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · refine ⟨b, Finset.mem_filter.mpr
                ⟨(mem_neighborFinset G v _).mpr hadj_ab, fun hbS ↦ ?_⟩, rfl⟩
              exact Set.disjoint_left.mp hdisj
                (Set.mem_iUnion₂.mpr ⟨s(v, b), he, Sym2.mem_mk_right v b⟩) hbS
            · refine ⟨a, Finset.mem_filter.mpr
                ⟨(mem_neighborFinset G v _).mpr hadj_ab.symm, fun haS ↦ ?_⟩, Sym2.eq_swap⟩
              exact Set.disjoint_left.mp hdisj
                (Set.mem_iUnion₂.mpr ⟨s(a, v), he, Sym2.mem_mk_left a v⟩) haS
          obtain ⟨u, huN, hseq⟩ := hex_u
          rw [hseq] at he
          let μ' := μ.erase s(v, u)
          have hμ'_mem : μ' ∈ G.matchingFinsets.filter fun μ' ↦
              Disjoint (⋃ (e : Sym2 V) (_ : e ∈ μ'), (e : Set V)) (insert u (insert v S)) := by
            simp only [Finset.mem_filter, mem_matchingFinsets, μ']
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · exact (Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans hmatch.1
            · intro e₁ he₁ e₂ he₂
              exact hmatch.2 (Finset.mem_of_mem_erase he₁) (Finset.mem_of_mem_erase he₂)
            · rw [Set.disjoint_left]
              intro x hx hxins
              obtain ⟨e₁, he₁, hxe₁⟩ := Set.mem_iUnion₂.mp hx
              have he₁_ne : e₁ ≠ s(v, u) := (Finset.mem_erase.mp he₁).1
              have he₁_μ : e₁ ∈ μ := (Finset.mem_erase.mp he₁).2
              simp only [Set.mem_insert_iff] at hxins
              rcases hxins with rfl | rfl | hxS
              · exact Set.disjoint_left.mp (hmatch.2 he₁_μ he he₁_ne) hxe₁
                  (Sym2.mem_mk_right v x)
              · exact Set.disjoint_left.mp (hmatch.2 he₁_μ he he₁_ne) hxe₁
                  (Sym2.mem_mk_left x u)
              · exact Set.disjoint_left.mp hdisj (Set.mem_iUnion₂.mpr ⟨e₁, he₁_μ, hxe₁⟩) hxS
          refine ⟨⟨⟨u, huN⟩, ⟨μ', hμ'_mem⟩⟩, Finset.mem_univ _, ?_⟩
          exact Finset.insert_erase he

end AcyclicMatchings

/-! ### 2. Pendant-Vertex Deletion and Edge-Deletion Expansions (Lemmas 2.3 and 2.5) -/

section DeletionExpansions

variable {V V₁ V₂ R : Type*} [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁]
  [Fintype V₂] [DecidableEq V₂] [CommRing R]

private def permSplitSubtypeLocal {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    {σ : Perm α // ∀ x : α, P x → P (σ x)} ≃ Perm {x : α // P x} × Perm {x : α // ¬ P x} where
  toFun σ :=
    let f : {x : α // P x} → {x : α // P x} := fun x ↦ ⟨σ.1 x.1, σ.2 x.1 x.2⟩
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨fun x y h ↦ Subtype.ext (σ.1.injective (congrArg Subtype.val h)), rfl⟩
    have hP_symm : ∀ x : α, P x → P (σ.1.symm x) := by
      intro x hx
      obtain ⟨z, hz⟩ := hf_bij.2 ⟨x, hx⟩
      have h1 : σ.1.symm x = z.1 := σ.1.symm_apply_eq.mpr (congrArg Subtype.val hz).symm
      exact h1 ▸ z.2
    ( { toFun := f
        invFun := fun x ↦ ⟨σ.1.symm x.1, hP_symm x.1 x.2⟩
        left_inv := fun _ ↦ Subtype.ext (σ.1.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (σ.1.apply_symm_apply _) },
      { toFun := fun x ↦ ⟨σ.1 x.1, fun h ↦ x.2 (by simpa using hP_symm (σ.1 x.1) h)⟩
        invFun := fun x ↦ ⟨σ.1.symm x.1, fun h ↦ x.2 (by simpa using σ.2 (σ.1.symm x.1) h)⟩
        left_inv := fun _ ↦ Subtype.ext (σ.1.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (σ.1.apply_symm_apply _) } )
  invFun p :=
    ⟨{ toFun := fun x ↦ if hx : P x then (p.1 ⟨x, hx⟩).1 else (p.2 ⟨x, hx⟩).1
       invFun := fun y ↦ if hy : P y then (p.1.symm ⟨y, hy⟩).1 else (p.2.symm ⟨y, hy⟩).1
       left_inv := fun x ↦ by
         by_cases hx : P x
         · have h1 : P (p.1 ⟨x, hx⟩).1 := (p.1 ⟨x, hx⟩).2
           simp [hx, h1]
         · have h1 : ¬ P (p.2 ⟨x, hx⟩).1 := (p.2 ⟨x, hx⟩).2
           simp [hx, h1]
       right_inv := fun y ↦ by
         by_cases hy : P y
         · have h1 : P (p.1.symm ⟨y, hy⟩).1 := (p.1.symm ⟨y, hy⟩).2
           simp [hy, h1]
         · have h1 : ¬ P (p.2.symm ⟨y, hy⟩).1 := (p.2.symm ⟨y, hy⟩).2
           simp [hy, h1] },
     fun x hx ↦ by simp [hx, (p.1 ⟨x, hx⟩).2]⟩
  left_inv σ := by
    ext x
    by_cases hx : P x <;> simp
  right_inv p := by
    ext x
    · simp [x.2]
    · simp [x.2]

/-- Pendant-vertex deletion recurrence (Lemma 2.3):
if `v` is a leaf of `G` adjacent to `u`, then `per L(G) = per L(G - v) + 2 * per L_u(G - v)`. -/
theorem permanent_lapMatrix_eq_of_isLeaf (G : SimpleGraph V) [DecidableRel G.Adj]
    {v u : V} (hv : G.IsLeaf v) (hvu : G.Adj v u) :
    (G.lapMatrix R).permanent =
      ((G.induce {x : V | x ≠ v}).lapMatrix R).permanent +
      2 * lapMinorPerm R (G.induce {x : V | x ≠ v}) {⟨u, G.ne_of_adj hvu.symm⟩} := by
  have hdeg_v : G.degree v = 1 := by
    obtain ⟨u', hvu', huniq⟩ := hv
    have hset : G.neighborFinset v = {u'} := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_singleton]
      exact ⟨huniq w, fun h ↦ h ▸ hvu'⟩
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]
  have hnbh_v : G.neighborFinset v = {u} := by
    have hcard : (G.neighborFinset v).card = 1 := by
      rw [card_neighborFinset_eq_degree, hdeg_v]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hu_mem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hvu
    rw [hw, Finset.mem_singleton] at hu_mem
    subst hu_mem
    exact hw
  have hcyc_v : cycleSubgraphsThroughVertex G v = ∅ := by
    classical
    rw [Finset.eq_empty_iff_forall_notMem]
    intro C hC
    obtain ⟨hC_cyc, hvC⟩ := mem_cycleSubgraphsThroughVertex.mp hC
    have hncard := hC_cyc.ncard_neighborSet_eq_two ⟨v, hvC⟩
    rw [← coe_neighborFinset, Set.ncard_coe_finset] at hncard
    have hgt1 : 1 < (C.coe.neighborFinset ⟨v, hvC⟩).card := by omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := Finset.one_lt_card.mp hgt1
    have hw₁_mem : w₁.1 ∈ G.neighborFinset v :=
      (mem_neighborFinset G v w₁.1).mpr (C.adj_sub ((mem_neighborFinset _ _ _).mp hw₁))
    have hw₂_mem : w₂.1 ∈ G.neighborFinset v :=
      (mem_neighborFinset G v w₂.1).mpr (C.adj_sub ((mem_neighborFinset _ _ _).mp hw₂))
    rw [hnbh_v, Finset.mem_singleton] at hw₁_mem hw₂_mem
    exact hwne (Subtype.ext (hw₁_mem.trans hw₂_mem.symm))
  rw [permanent_lapMatrix_eq_degree_mul_add_sum G v, hdeg_v, Nat.cast_one, one_mul,
    hnbh_v, Finset.sum_singleton, hcyc_v, Finset.sum_empty, mul_zero, add_zero]
  let G' := G.induce {x : V | x ≠ v}
  let u' : {x : V | x ≠ v} := ⟨u, G.ne_of_adj hvu.symm⟩
  have hdeg_u : G.degree u = G'.degree u' + 1 := by
    have hset : G.neighborFinset u =
        insert v ((G'.neighborFinset u').map ⟨Subtype.val, Subtype.val_injective⟩) := by
      ext x
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map, comap_adj,
        Function.Embedding.coeFn_mk, G', u']
      refine ⟨fun hux ↦ ?_, ?_⟩
      · by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨⟨x, hxv⟩, hux, rfl⟩
      · rintro (rfl | ⟨⟨x, hxv⟩, hux, rfl⟩)
        · exact hvu.symm
        · exact hux
    have hv_not : v ∉ (G'.neighborFinset u').map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hv_not,
      Finset.card_map, card_neighborFinset_eq_degree]
  have hdeg_ne : ∀ x : {x : V | x ≠ v}, x ≠ u' → G.degree x.1 = G'.degree x := by
    intro x hxu
    have hset : G.neighborFinset x.1 =
        (G'.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_map, comap_adj,
        Function.Embedding.coeFn_mk, G']
      refine ⟨fun hxz ↦ ?_, ?_⟩
      · have hzv : z ≠ v := fun h ↦ by
          have hz_mem : x.1 ∈ G.neighborFinset v :=
            (mem_neighborFinset G v x.1).mpr (by rw [h] at hxz; exact G.adj_symm hxz)
          rw [hnbh_v, Finset.mem_singleton] at hz_mem
          exact hxu (Subtype.ext hz_mem)
        exact ⟨⟨z, hzv⟩, hxz, rfl⟩
      · rintro ⟨⟨z, hzv⟩, hxz, rfl⟩
        exact hxz
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_map, card_neighborFinset_eq_degree]
  have hLv : lapMinorPerm R G {v} =
      (G'.lapMatrix R).permanent + lapMinorPerm R G' {u'} := by
    let A := (G'.lapMatrix R).updateRow u' (fun y ↦ G'.lapMatrix R u' y + if y = u' then 1 else 0)
    have hA_eq : lapMinorPerm R G {v} = A.permanent := by
      rw [lapMinorPerm_eq_permanent, Matrix.permanent, Matrix.permanent]
      let e : {x : V // x ∉ ({v} : Set V)} ≃ {x : V | x ≠ v} :=
        ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ ↦ ?_
      refine Fintype.prod_equiv e _ _ fun x ↦ ?_
      rw [lapMinor_apply]
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, e, A, Matrix.updateRow_apply]
      by_cases hxu : (⟨x.1, x.2⟩ : {x : V | x ≠ v}) = u'
      · have hx_eq : x = ⟨u, G.ne_of_adj hvu.symm⟩ := Subtype.ext (congrArg Subtype.val hxu)
        subst hx_eq
        by_cases hσ : σ ⟨u, G.ne_of_adj hvu.symm⟩ = ⟨u, G.ne_of_adj hvu.symm⟩
        · simp [hσ, u', SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix, hdeg_u]
        · have hne : (σ ⟨u, G.ne_of_adj hvu.symm⟩).1 ≠ u := fun h ↦ hσ (Subtype.ext h)
          simp [u', Subtype.ext_iff, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix, hne, G']
      · by_cases hσ : σ x = x
        · simp [hσ, hxu, u', SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix, hdeg_ne ⟨x.1, x.2⟩ hxu]
        · have hne : (σ x).1 ≠ x.1 := fun h ↦ hσ (Subtype.ext h)
          have hxu' : x.1 ≠ u := fun h ↦ hxu (Subtype.ext h)
          have hne_sub : (⟨(σ x).1, (σ x).2⟩ : {x : V | x ≠ v}) ≠ ⟨x.1, x.2⟩ :=
            fun h ↦ hne (congrArg Subtype.val h)
          by_cases hσu : (⟨(σ x).1, (σ x).2⟩ : {x : V | x ≠ v}) = u'
          · have hσu' : (σ x).1 = u := congrArg Subtype.val hσu
            simp [hσu', hxu', hxu'.symm, u', Subtype.ext_iff, SimpleGraph.lapMatrix,
              SimpleGraph.degMatrix, SimpleGraph.adjMatrix, G', comap_adj]
          · simp [hσu, u', SimpleGraph.lapMatrix,
              SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hne, hne_sub, G', comap_adj]
    have hminor_sub : ∀ j : {x : V | x ≠ v},
        ((A.submatrix (Subtype.val : {x : {x : V | x ≠ v} // x ≠ u'} → {x : V | x ≠ v})
          (Subtype.val : {y : {x : V | x ≠ v} // y ≠ j} → {x : V | x ≠ v})).reindex
          (Fintype.equivOfCardEq (by simp)) (Equiv.refl _)).permanent =
        (((G'.lapMatrix R).submatrix
          (Subtype.val : {x : {x : V | x ≠ v} // x ≠ u'} → {x : V | x ≠ v})
          (Subtype.val : {y : {x : V | x ≠ v} // y ≠ j} → {x : V | x ≠ v})).reindex
          (Fintype.equivOfCardEq (by simp)) (Equiv.refl _)).permanent := by
      intro j
      congr 1
      ext x y
      simp only [Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl, Matrix.submatrix_apply,
        id_eq, A, Matrix.updateRow_apply, ite_eq_right_iff]
      have h2 := ((Fintype.equivOfCardEq (by simp :
        Fintype.card {x : {x : V | x ≠ v} // x ≠ u'} =
          Fintype.card {y : {x : V | x ≠ v} // y ≠ j})).symm x).2
      exact fun h ↦ absurd h h2
    rw [hA_eq, permanent_eq_sum_row A u', permanent_eq_sum_row (G'.lapMatrix R) u']
    have hsum_eq :
        (∑ j : {x : V | x ≠ v},
          A u' j *
            ((A.submatrix (Subtype.val : {x : {x : V | x ≠ v} // x ≠ u'} → {x : V | x ≠ v})
              (Subtype.val : {y : {x : V | x ≠ v} // y ≠ j} → {x : V | x ≠ v})).reindex
              (Fintype.equivOfCardEq (by simp)) (Equiv.refl _)).permanent) =
        ∑ j : {x : V | x ≠ v},
          A u' j *
            (((G'.lapMatrix R).submatrix
              (Subtype.val : {x : {x : V | x ≠ v} // x ≠ u'} → {x : V | x ≠ v})
              (Subtype.val : {y : {x : V | x ≠ v} // y ≠ j} → {x : V | x ≠ v})).reindex
              (Fintype.equivOfCardEq (by simp)) (Equiv.refl _)).permanent :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hminor_sub j]
    rw [hsum_eq]
    have hrowA : ∀ j : {x : V | x ≠ v},
        A u' j = G'.lapMatrix R u' j + if j = u' then (1 : R) else 0 := fun j ↦ by
      dsimp only [A]
      rw [Matrix.updateRow_apply]
      by_cases hj : j = u' <;> simp [hj]
    simp_rw [hrowA, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single u'
      (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ u') h)]
    simp only [↓reduceIte, one_mul]
    have hperm_reindex :
        ∀ (M : Matrix {x : {x : V | x ≠ v} // x ≠ u'} {x : {x : V | x ≠ v} // x ≠ u'} R)
          (e1 : {x : {x : V | x ≠ v} // x ≠ u'} ≃ {x : {x : V | x ≠ v} // x ≠ u'}),
          (M.reindex e1 (Equiv.refl _)).permanent = M.permanent := by
      intro M e1
      exact Fintype.sum_equiv (Equiv.mulLeft e1.symm) _ _ fun _ ↦ rfl
    rw [hperm_reindex, lapMinorPerm_eq_permanent, Matrix.permanent, Matrix.permanent]
    let eU : {x : {x : V | x ≠ v} // x ≠ u'} ≃
        {x : {x : V | x ≠ v} // x ∉ ({u'} : Set {x : V | x ≠ v})} :=
      ⟨fun x ↦ ⟨x.1, Set.mem_singleton_iff.not.mpr x.2⟩,
       fun x ↦ ⟨x.1, Set.mem_singleton_iff.not.mp x.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine Fintype.sum_equiv (Equiv.permCongr eU) _ _ fun σ ↦ ?_
    refine Fintype.prod_equiv eU _ _ fun x ↦ ?_
    simp [eU, Equiv.permCongr_apply, lapMinor_apply]
  have hLuv : lapMinorPerm R G {u, v} = lapMinorPerm R G' {u'} := by
    have hnbh_v_not : ∀ x : V, x ∉ insert v ({u} : Set V) → ¬ G.Adj x v := by
      intro x hx hadj
      have hx_mem : x ∈ G.neighborFinset v :=
        (mem_neighborFinset G v x).mpr hadj.symm
      rw [hnbh_v, Finset.mem_singleton] at hx_mem
      exact hx (Set.mem_insert_of_mem v (Set.mem_singleton_iff.mpr hx_mem))
    have h1 := lapMinorPerm_induce_ne (R := R) G v {u} hnbh_v_not
    have hset : ({x : {x : V | x ≠ v} | x.1 ∈ ({u} : Set V)} : Set {x : V | x ≠ v}) = {u'} := by
      ext x
      simp [u', Subtype.ext_iff]
    rw [hset, Set.pair_comm] at h1
    exact h1.symm
  rw [hLv, hLuv]
  ring

/-- Iterated leaf-attachment permanent formula:
`per L(attachLeaves H u r) = per L(H) + 2 * r * per L_u(H)`. -/
theorem permanent_lapMatrix_attachLeaves (H : SimpleGraph V) [DecidableRel H.Adj]
    (u : V) (r : ℕ) :
    ((attachLeaves H u r).lapMatrix R).permanent =
      (H.lapMatrix R).permanent + 2 * (r : R) * lapMinorPerm R H {u} := by
  induction r with
  | zero =>
    let e : attachLeaves H u 0 ≃g H :=
      { toFun := fun x ↦ match x with | .inl a => a | .inr k => Fin.elim0 k
        invFun := .inl
        left_inv := fun x ↦ match x with | .inl _ => rfl | .inr k => Fin.elim0 k
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          rintro (a | k) (b | l)
          · simp
          · exact Fin.elim0 l
          · exact Fin.elim0 k
          · exact Fin.elim0 k }
    rw [Iso.permanent_lapMatrix_eq R e]
    simp
  | succ r ih =>
    let G := attachLeaves H u (r + 1)
    let v : V ⊕ Fin (r + 1) := .inr (Fin.last r)
    have hv_leaf : G.IsLeaf v := by
      rw [SimpleGraph.isLeaf_iff_degree_eq_one]
      exact degree_attachLeaves_inr H u (r + 1) (Fin.last r)
    have hvu : G.Adj v (.inl u) := rfl
    rw [permanent_lapMatrix_eq_of_isLeaf G hv_leaf hvu]
    let eDel : G.induce {x : V ⊕ Fin (r + 1) | x ≠ v} ≃g attachLeaves H u r :=
      { toFun := fun x ↦ match hx : x.1 with
          | .inl a => .inl a
          | .inr k => .inr ⟨k.1, by
              have hne : k ≠ Fin.last r := fun h ↦ x.2 (hx.trans (congrArg Sum.inr h))
              have hk : k.1 ≠ r := fun h ↦ hne (Fin.ext h)
              omega⟩
        invFun := fun x ↦ match x with
          | .inl a => ⟨.inl a, Sum.inl_ne_inr⟩
          | .inr k => ⟨.inr k.castSucc, fun h ↦ by
              have h1 := Sum.inr.inj h
              have h2 := congrArg Fin.val h1
              simp at h2
              omega⟩
        left_inv := fun x ↦ by
          rcases x with ⟨a | k, hx⟩ <;> rfl
        right_inv := fun x ↦ by
          rcases x with a | k <;> rfl
        map_rel_iff' := by
          rintro ⟨a | k, ha⟩ ⟨b | l, hb⟩ <;> simp [G] }
    rw [Iso.permanent_lapMatrix_eq R eDel, ih]
    have hminor_eq : lapMinorPerm R (G.induce {x : V ⊕ Fin (r + 1) | x ≠ v})
        {⟨.inl u, G.ne_of_adj hvu.symm⟩} = lapMinorPerm R (attachLeaves H u r) {.inl u} := by
      have h1 := Iso.lapMinorPerm_eq (R := R) eDel {⟨.inl u, G.ne_of_adj hvu.symm⟩}
      have hset : (eDel '' ({⟨.inl u, G.ne_of_adj hvu.symm⟩} : Set _)) = {.inl u} := by
        ext x; simp [eDel]
      rwa [hset] at h1
    rw [hminor_eq]
    have hminor_H : lapMinorPerm R (attachLeaves H u r) {.inl u} = lapMinorPerm R H {u} := by
      classical
      rw [lapMinorPerm_eq_permanent, lapMinorPerm_eq_permanent]
      let eSub : {x : V ⊕ Fin r // x ∉ ({.inl u} : Set (V ⊕ Fin r))} ≃
          {x : V // x ∉ ({u} : Set V)} ⊕ Fin r :=
        { toFun := fun x ↦ match hx : x.1 with
            | .inl a => .inl ⟨a, fun h ↦ x.2 (hx.trans (congrArg Sum.inl h))⟩
            | .inr k => .inr k
          invFun := fun x ↦ match x with
            | .inl a => ⟨.inl a.1, fun h ↦ a.2 (Sum.inl.inj h)⟩
            | .inr k => ⟨.inr k, Sum.inr_ne_inl⟩
          left_inv := fun x ↦ by rcases x with ⟨a | k, hx⟩ <;> rfl
          right_inv := fun x ↦ by rcases x with a | k <;> rfl }
      let ePerm : Perm {x : V ⊕ Fin r // x ∉ ({.inl u} : Set (V ⊕ Fin r))} ≃
          Perm ({x : V // x ∉ ({u} : Set V)} ⊕ Fin r) := Equiv.permCongr eSub
      rw [Matrix.permanent, Matrix.permanent]
      have hperm_H :
          (∑ σ : Perm {x : V ⊕ Fin r // x ∉ ({.inl u} : Set (V ⊕ Fin r))},
            ∏ i, lapMinor R (attachLeaves H u r) {.inl u} (σ i) i) =
          ∑ τ : Perm ({x : V // x ∉ ({u} : Set V)} ⊕ Fin r),
            ∏ x, lapMinor R (attachLeaves H u r) {.inl u} (eSub.symm x) (eSub.symm (τ x)) := by
        refine Finset.sum_nbij ePerm (fun _ _ ↦ Finset.mem_univ _) (Equiv.injective _).injOn
          (fun τ _ ↦ ⟨ePerm.symm τ, Finset.mem_univ _, ePerm.apply_symm_apply _⟩)
          fun σ _ ↦ ?_
        refine Finset.prod_nbij eSub (fun _ _ ↦ Finset.mem_univ _) (Equiv.injective _).injOn
          (fun y _ ↦ ⟨eSub.symm y, Finset.mem_univ _, eSub.apply_symm_apply _⟩)
          fun x _ ↦ ?_
        rw [lapMinor_apply, lapMinor_apply]
        simp only [ePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        by_cases hσx : σ x = x
        · simp [hσx]
        · have hne : (σ x).1 ≠ x.1 := fun h ↦ hσx (Subtype.ext h)
          simp [hne, hne.symm, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
            (attachLeaves H u r).adj_comm]
      rw [hperm_H]
      let P_fix := Finset.univ.filter fun σ : Perm ({x : V // x ∉ ({u} : Set V)} ⊕ Fin r) ↦
        ∀ k : Fin r, σ (.inr k) = .inr k
      have hsum_fix : (∑ σ : Perm ({x : V // x ∉ ({u} : Set V)} ⊕ Fin r),
          ∏ x, lapMinor R (attachLeaves H u r) {Sum.inl u} (eSub.symm x) (eSub.symm (σ x))) =
          ∑ σ ∈ P_fix,
            ∏ x, lapMinor R (attachLeaves H u r) {Sum.inl u} (eSub.symm x) (eSub.symm (σ x)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hfix : ∀ k : Fin r, σ (.inr k) = .inr k
        · simp [hfix]
        · simp only [hfix, ↓reduceIte]
          push Not at hfix
          obtain ⟨k, hk⟩ := hfix
          refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr k)) ?_
          rw [lapMinor_apply]
          have hne_sub : (eSub.symm (.inr k)).1 ≠ (eSub.symm (σ (.inr k))).1 := by
            intro heq
            exact hk (eSub.symm.injective (Subtype.ext heq)).symm
          have hadj_not : ¬ (attachLeaves H u r).Adj (eSub.symm (.inr k)).1
              (eSub.symm (σ (.inr k))).1 := by
            rcases hσk : σ (.inr k) with a | l
            · simp only [eSub, Equiv.coe_fn_symm_mk, attachLeaves_adj_inr_inl]
              exact a.2
            · simp [eSub]
          simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
            hne_sub, hadj_not]
      rw [hsum_fix]
      let eEmb : Perm {x : V // x ∉ ({u} : Set V)} ≃ P_fix :=
        { toFun := fun τ ↦
            ⟨{ toFun := Sum.map τ id
               invFun := Sum.map τ.symm id
               left_inv := fun x ↦ by rcases x with a | k <;> simp
               right_inv := fun x ↦ by rcases x with a | k <;> simp },
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ rfl⟩⟩
          invFun := fun σ ↦
            let toF : {x : V // x ∉ ({u} : Set V)} → {x : V // x ∉ ({u} : Set V)} := fun a ↦
              match h : σ.1 (.inl a) with
              | .inl b => b
              | .inr k => absurd (h.trans ((Finset.mem_filter.mp σ.2).2 k).symm)
                  (fun h1 ↦ Sum.inl_ne_inr (Equiv.injective σ.1 h1))
            let invF : {x : V // x ∉ ({u} : Set V)} → {x : V // x ∉ ({u} : Set V)} := fun b ↦
              match h : σ.1.symm (.inl b) with
              | .inl a => a
              | .inr k => absurd ((congrArg σ.1 h).trans ((Finset.mem_filter.mp σ.2).2 k))
                  (by rw [Equiv.apply_symm_apply]; exact Sum.inl_ne_inr)
            { toFun := toF
              invFun := invF
              left_inv := fun a ↦ by
                dsimp only [toF]
                split
                · next b hb =>
                  have h1 : σ.1.symm (.inl b) = .inl a :=
                    (Equiv.symm_apply_eq σ.1).mpr hb.symm
                  dsimp only [invF]
                  split
                  · next a' ha' => exact Sum.inl.inj (ha'.symm.trans h1)
                  · next k hk => exact absurd (hk.symm.trans h1) Sum.inr_ne_inl
                · next k hk =>
                  exact absurd (hk.trans ((Finset.mem_filter.mp σ.2).2 k).symm)
                    (fun h1 ↦ Sum.inl_ne_inr (Equiv.injective σ.1 h1))
              right_inv := fun b ↦ by
                dsimp only [invF]
                split
                · next a ha =>
                  have h1 : σ.1 (.inl a) = .inl b := by
                    calc σ.1 (.inl a) = σ.1 (σ.1.symm (.inl b)) := congrArg σ.1 ha.symm
                      _ = .inl b := Equiv.apply_symm_apply σ.1 (.inl b)
                  dsimp only [toF]
                  split
                  · next b' hb' => exact Sum.inl.inj (hb'.symm.trans h1)
                  · next k hk => exact absurd (hk.symm.trans h1) Sum.inr_ne_inl
                · next k hk =>
                  exact absurd ((congrArg σ.1 hk).trans ((Finset.mem_filter.mp σ.2).2 k))
                    (by rw [Equiv.apply_symm_apply]; exact Sum.inl_ne_inr) }
          left_inv := fun τ ↦ by ext a; simp
          right_inv := fun σ ↦ by
            ext (a | k)
            · simp only [Equiv.coe_fn_mk, Sum.map_inl]
              split
              · next b hb => exact hb.symm
              · next k hk =>
                exact absurd (hk.trans ((Finset.mem_filter.mp σ.2).2 k).symm)
                  (fun h1 ↦ Sum.inl_ne_inr (Equiv.injective σ.1 h1))
            · simp [(Finset.mem_filter.mp σ.2).2 k] }
      rw [← Finset.sum_coe_sort P_fix]
      refine (Fintype.sum_equiv eEmb _ _ fun τ ↦ ?_).symm
      rw [Fintype.prod_sum_type]
      have hprod_r : (∏ k : Fin r,
          lapMinor R (attachLeaves H u r) {Sum.inl u}
            (eSub.symm (.inr k)) (eSub.symm ((eEmb τ).1 (.inr k)))) = 1 := by
        refine Finset.prod_eq_one fun k _ ↦ ?_
        rw [lapMinor_apply]
        simp [eEmb, eSub, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
          degree_attachLeaves_inr H u r k]
      rw [hprod_r, mul_one]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [lapMinor_apply, lapMinor_apply]
      simp only [eEmb, eSub, Equiv.coe_fn_mk, Sum.map_inl]
      by_cases hτ : τ a = a
      · simp [hτ, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
          degree_attachLeaves_inl_of_ne H a.2 r]
      · have hne : (τ a).1 ≠ a.1 := fun h ↦ hτ (Subtype.ext h)
        simp [hne, hne.symm, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
          H.adj_comm]
    rw [hminor_H]
    push_cast
    ring

/-- Edge-deletion expansion of `per L(G)` (Lemma 2.5):
for any edge `G.Adj u v`,
`per L(G) = per L(G - e) + per L_v(G - e) + per L_u(G - e) + 2 * per L_{u, v}(G)`
`  + 2 * ∑_{C ∈ C_G(e)} (-1)^|V(C)| per L_{V(C)}(G)`. -/
theorem permanent_lapMatrix_eq_deleteEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    (G.lapMatrix R).permanent =
      ((G.deleteEdges {s(u, v)}).lapMatrix R).permanent +
      lapMinorPerm R (G.deleteEdges {s(u, v)}) {v} +
      lapMinorPerm R (G.deleteEdges {s(u, v)}) {u} +
      2 * lapMinorPerm R G {u, v} +
      2 * ∑ C ∈ cycleSubgraphsThroughEdge G u v,
        (-1 : R) ^ C.verts.ncard * lapMinorPerm R G C.verts := by
  classical
  let G' := G.deleteEdges {s(u, v)}
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hdeg_u : G.degree u = G'.degree u + 1 := by
    have hset : G.neighborFinset u = insert v (G'.neighborFinset u) := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_insert, deleteEdges_adj, Set.mem_singleton_iff,
        Sym2.eq_iff, G']
      refine ⟨fun huw ↦ ?_, ?_⟩
      · by_cases hwv : w = v
        · exact Or.inl hwv
        · refine Or.inr ⟨huw, ?_⟩
          rintro (⟨_, h1⟩ | ⟨h1, _⟩)
          · exact hwv h1
          · exact hne_uv h1
      · rintro (rfl | ⟨huw, _⟩)
        · exact huv
        · exact huw
    have hv_not : v ∉ G'.neighborFinset u := by
      simp [mem_neighborFinset, deleteEdges_adj, G']
    rw [← card_neighborFinset_eq_degree G u, hset, Finset.card_insert_of_notMem hv_not,
      card_neighborFinset_eq_degree G' u]
  have hdeg_v : G.degree v = G'.degree v + 1 := by
    have hset : G.neighborFinset v = insert u (G'.neighborFinset v) := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_insert, deleteEdges_adj, Set.mem_singleton_iff,
        Sym2.eq_iff, G']
      refine ⟨fun hvw ↦ ?_, ?_⟩
      · by_cases hwu : w = u
        · exact Or.inl hwu
        · refine Or.inr ⟨hvw, ?_⟩
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hne_uv.symm h1
          · exact hwu h2
      · rintro (rfl | ⟨hvw, _⟩)
        · exact huv.symm
        · exact hvw
    have hu_not : u ∉ G'.neighborFinset v := by
      simp [mem_neighborFinset, deleteEdges_adj, G', Sym2.eq_swap]
    rw [← card_neighborFinset_eq_degree G v, hset, Finset.card_insert_of_notMem hu_not,
      card_neighborFinset_eq_degree G' v]
  have hdeg_other : ∀ w : V, w ≠ u → w ≠ v → G.degree w = G'.degree w := by
    intro w hwu hwv
    have hset : G.neighborFinset w = G'.neighborFinset w := by
      ext z
      simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, G']
      refine ⟨fun hwz ↦ ⟨hwz, ?_⟩, fun h ↦ h.1⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hwu h1
      · exact hwv h1
    rw [← card_neighborFinset_eq_degree G w, hset, card_neighborFinset_eq_degree G' w]
  have hminor_v_not : ∀ S : Set V, u ∈ S → v ∉ S →
      lapMinorPerm R G S = lapMinorPerm R G' S + lapMinorPerm R G' (insert v S) := by
    intro S huS hvS
    have hupd := lapMinorPerm_update_diag (R := R) G' S hvS 1
    rw [one_mul] at hupd
    refine Eq.trans ?_ hupd
    simp only [lapMinorPerm_eq_permanent, Matrix.permanent]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
    rw [lapMinor_apply, Matrix.updateRow_apply]
    by_cases hxv : x = ⟨v, hvS⟩
    · subst hxv
      by_cases hσ : σ ⟨v, hvS⟩ = ⟨v, hvS⟩
      · simp [hσ, lapMinor_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix, hdeg_v]
      · have hne : (σ ⟨v, hvS⟩).1 ≠ v := fun h ↦ hσ (Subtype.ext h)
        have hne_u : (σ ⟨v, hvS⟩).1 ≠ u := fun h ↦ (σ ⟨v, hvS⟩).2 (h ▸ huS)
        simp [hσ, lapMinor_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix, hne, hne_u, G', deleteEdges_adj]
    · by_cases hσ : σ x = x
      · have hxu : x.1 ≠ u := fun h ↦ x.2 (h ▸ huS)
        have hxv' : x.1 ≠ v := fun h ↦ hxv (Subtype.ext h)
        simp [hσ, hxv, lapMinor_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix, hdeg_other x.1 hxu hxv']
      · have hne : (σ x).1 ≠ x.1 := fun h ↦ hσ (Subtype.ext h)
        have hxu : x.1 ≠ u := fun h ↦ x.2 (h ▸ huS)
        have hxv' : x.1 ≠ v := fun h ↦ hxv (Subtype.ext h)
        have hσu : (σ x).1 ≠ u := fun h ↦ (σ x).2 (h ▸ huS)
        by_cases hσv : σ x = ⟨v, hvS⟩
        · simp [hxv, hσv, lapMinor_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix, hxu, hxv', Matrix.diagonal_apply_ne _ hxv'.symm,
            G', deleteEdges_adj]
        · simp [hσv, lapMinor_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix, hne, hxu, hσu, G', deleteEdges_adj]
  have hminor_both : ∀ S : Set V, u ∈ S → v ∈ S →
      lapMinorPerm R G S = lapMinorPerm R G' S := by
    intro S huS hvS
    simp only [lapMinorPerm_eq_permanent, Matrix.permanent]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
    rw [lapMinor_apply, lapMinor_apply]
    have hxu : x.1 ≠ u := fun h ↦ x.2 (h ▸ huS)
    have hxv : x.1 ≠ v := fun h ↦ x.2 (h ▸ hvS)
    by_cases hσ : σ x = x
    · simp [hσ, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        hdeg_other x.1 hxu hxv]
    · have hne : (σ x).1 ≠ x.1 := fun h ↦ hσ (Subtype.ext h)
      simp [hne, hxu, hxv, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        G', deleteEdges_adj]
  rw [permanent_lapMatrix_eq_degree_mul_add_sum G u,
    permanent_lapMatrix_eq_degree_mul_add_sum G' u,
    lapMinorPerm_eq_degree_mul_add_sum G' {v} (Set.notMem_singleton_iff.mpr hne_uv)]
  have hnbh_split : (∑ w ∈ G.neighborFinset u, lapMinorPerm R G {w, u}) =
      lapMinorPerm R G {v, u} + ∑ w ∈ G'.neighborFinset u, lapMinorPerm R G {w, u} := by
    have hset : G.neighborFinset u = insert v (G'.neighborFinset u) := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_insert, deleteEdges_adj, Set.mem_singleton_iff,
        Sym2.eq_iff, G']
      refine ⟨fun huw ↦ ?_, ?_⟩
      · by_cases hwv : w = v
        · exact Or.inl hwv
        · refine Or.inr ⟨huw, ?_⟩
          rintro (⟨_, h1⟩ | ⟨h1, _⟩)
          · exact hwv h1
          · exact hne_uv h1
      · rintro (rfl | ⟨huw, _⟩)
        · exact huv
        · exact huw
    have hv_not : v ∉ G'.neighborFinset u := by simp [mem_neighborFinset, deleteEdges_adj, G']
    rw [hset, Finset.sum_insert hv_not]
  rw [hnbh_split]
  have hnbh_terms : (∑ w ∈ G'.neighborFinset u, lapMinorPerm R G {w, u}) =
      (∑ w ∈ G'.neighborFinset u, lapMinorPerm R G' {w, u}) +
      ∑ w ∈ G'.neighborFinset u with w ∉ ({v} : Set V),
        lapMinorPerm R G' (insert w (insert u {v})) := by
    have hfilter_eq : ((G'.neighborFinset u).filter fun w ↦ w ∉ ({v} : Set V)) =
        G'.neighborFinset u := by
      ext w
      simp only [Finset.mem_filter, mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
        Sym2.eq_iff, G', and_iff_left_iff_imp]
      rintro ⟨_, hne⟩ rfl
      exact hne (Or.inl ⟨trivial, rfl⟩)
    rw [hfilter_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwv : w ≠ v := by
      intro h; subst h
      simp [mem_neighborFinset, deleteEdges_adj, G'] at hw
    have h1 := hminor_v_not {w, u} (Set.mem_insert_of_mem w (Set.mem_singleton u))
      (by simp [hwv.symm, hne_uv.symm])
    have hins : insert v ({w, u} : Set V) = insert w (insert u {v}) := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hins] at h1
  rw [hnbh_terms]
  have hcyc_part : (∑ C ∈ cycleSubgraphsThroughVertex G u,
      (-1 : R) ^ C.verts.ncard * lapMinorPerm R G C.verts) =
      (∑ C ∈ cycleSubgraphsThroughEdge G u v,
        (-1 : R) ^ C.verts.ncard * lapMinorPerm R G C.verts) +
      ∑ C' ∈ cycleSubgraphsThroughVertex G' u,
        (-1 : R) ^ C'.verts.ncard * lapMinorPerm R G C'.verts := by
    rw [← Finset.sum_filter_add_sum_filter_not (cycleSubgraphsThroughVertex G u)
      (fun C ↦ C.Adj u v)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext C
      simp only [Finset.mem_filter, mem_cycleSubgraphsThroughVertex, mem_cycleSubgraphsThroughEdge]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, C.edge_vert h.2⟩, h.2⟩⟩
    · let toG : G'.Subgraph → G.Subgraph := fun C' ↦
        { verts := C'.verts
          Adj := C'.Adj
          adj_sub := fun h ↦ (deleteEdges_adj.mp (C'.adj_sub h)).1
          edge_vert := fun h ↦ C'.edge_vert h
          symm := C'.symm }
      refine (Finset.sum_bij (fun C' _ ↦ toG C') ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro C' hC'
        obtain ⟨hC'_cyc, huC'⟩ := mem_cycleSubgraphsThroughVertex.mp hC'
        simp only [Finset.mem_filter, mem_cycleSubgraphsThroughVertex]
        refine ⟨⟨⟨hC'_cyc.1, hC'_cyc.2.1, hC'_cyc.2.2⟩, huC'⟩, fun hadj ↦ ?_⟩
        have hadj' := deleteEdges_adj.mp (C'.adj_sub hadj)
        exact hadj'.2 (Set.mem_singleton_iff.mpr rfl)
      · intro C₁ _ C₂ _ h
        ext x y
        · exact Set.ext_iff.mp (congrArg Subgraph.verts h) x
        · exact iff_of_eq (congrFun₂ (congrArg Subgraph.Adj h) x y)
      · intro C hC
        simp only [Finset.mem_filter, mem_cycleSubgraphsThroughVertex] at hC
        let C' : G'.Subgraph :=
          { verts := C.verts
            Adj := C.Adj
            adj_sub := fun h ↦ deleteEdges_adj.mpr ⟨C.adj_sub h, fun he ↦ by
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
              rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hC.2 h
              · exact hC.2 (C.symm.symm _ _ h)⟩
            edge_vert := fun h ↦ C.edge_vert h
            symm := C.symm }
        refine ⟨C', mem_cycleSubgraphsThroughVertex.mpr ⟨⟨hC.1.1.1, hC.1.1.2.1, hC.1.1.2.2⟩,
          hC.1.2⟩, ?_⟩
        ext x y <;> rfl
  rw [hcyc_part]
  have hcyc_G' : (∑ C' ∈ cycleSubgraphsThroughVertex G' u,
      (-1 : R) ^ C'.verts.ncard * lapMinorPerm R G C'.verts) =
      (∑ C' ∈ cycleSubgraphsThroughVertex G' u,
        (-1 : R) ^ C'.verts.ncard * lapMinorPerm R G' C'.verts) +
      ∑ C' ∈ cycleSubgraphsThroughVertex G' u with Disjoint C'.verts ({v} : Set V),
        (-1 : R) ^ C'.verts.ncard * lapMinorPerm R G' (C'.verts ∪ {v}) := by
    have hdisj_eq : ((cycleSubgraphsThroughVertex G' u).filter fun C' ↦ v ∉ C'.verts) =
        (cycleSubgraphsThroughVertex G' u).filter fun C' ↦ Disjoint C'.verts ({v} : Set V) := by
      ext C'
      simp only [Finset.mem_filter, Set.disjoint_singleton_right]
    have hpart1 : (∑ C' ∈ (cycleSubgraphsThroughVertex G' u).filter (fun C' ↦ v ∈ C'.verts),
        (-1 : R) ^ C'.verts.ncard * lapMinorPerm R G C'.verts) =
        ∑ C' ∈ (cycleSubgraphsThroughVertex G' u).filter (fun C' ↦ v ∈ C'.verts),
          (-1 : R) ^ C'.verts.ncard * lapMinorPerm R G' C'.verts := by
      refine Finset.sum_congr rfl fun C' hC' ↦ ?_
      simp only [Finset.mem_filter, mem_cycleSubgraphsThroughVertex] at hC'
      rw [hminor_both C'.verts hC'.1.2 hC'.2]
    have hpart2 : (∑ C' ∈ (cycleSubgraphsThroughVertex G' u).filter (fun C' ↦ v ∉ C'.verts),
        (-1 : R) ^ C'.verts.ncard * lapMinorPerm R G C'.verts) =
        (∑ C' ∈ (cycleSubgraphsThroughVertex G' u).filter (fun C' ↦ v ∉ C'.verts),
          (-1 : R) ^ C'.verts.ncard * lapMinorPerm R G' C'.verts) +
        ∑ C' ∈ (cycleSubgraphsThroughVertex G' u).filter
            (fun C' ↦ Disjoint C'.verts ({v} : Set V)),
          (-1 : R) ^ C'.verts.ncard * lapMinorPerm R G' (C'.verts ∪ {v}) := by
      rw [← hdisj_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C' hC' ↦ ?_
      simp only [Finset.mem_filter, mem_cycleSubgraphsThroughVertex] at hC'
      rw [hminor_v_not C'.verts hC'.1.2 hC'.2, Set.union_singleton, mul_add]
    rw [← Finset.sum_filter_add_sum_filter_not (cycleSubgraphsThroughVertex G' u)
        (fun C' ↦ v ∈ C'.verts), hpart1, hpart2, ← add_assoc,
      Finset.sum_filter_add_sum_filter_not (cycleSubgraphsThroughVertex G' u)
        (fun C' ↦ v ∈ C'.verts)]
  rw [hcyc_G', hminor_v_not {u} (Set.mem_singleton u) (by simp [hne_uv.symm])]
  have hpair_vu : ({v, u} : Set V) = {u, v} := Set.pair_comm v u
  have hins_uv : insert u ({v} : Set V) = {u, v} := rfl
  have hG'_u : lapMinorPerm R (G.deleteEdges {s(u, v)}) {u} = lapMinorPerm R G' {u} := rfl
  have hsum_nbh_eq :
      (∑ w ∈ G'.neighborFinset u with w ∉ ({v} : Set V),
        lapMinorPerm R G' (insert w (insert u {v}))) =
      ∑ w ∈ G'.neighborFinset u, lapMinorPerm R G' (insert w (insert u {v})) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot ↦ ?_
    simp only [Finset.mem_filter, hw, true_and, not_not] at hnot
    subst hnot
    simp [mem_neighborFinset, deleteEdges_adj, G'] at hw
  rw [hpair_vu, hins_uv, hG'_u, hminor_both {u, v} (Set.mem_insert u _)
    (Set.mem_insert_of_mem u (Set.mem_singleton v)), hdeg_u]
  simp only [Finset.sum_filter, Set.mem_singleton_iff]
  push_cast
  ring

/-- Bridge-grafting permanent factorization (Lemma 2.8 (iii), `line 371`):
`per L(graftTree H T₂ u v) = per L(H) * per L(T₂) + per L_u(H) * per L(T₂)`
`  + per L(H) * per L_v(T₂) + 2 * per L_u(H) * per L_v(T₂)`. -/
theorem permanent_lapMatrix_graftTree (H : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    [DecidableRel H.Adj] [DecidableRel T₂.Adj] (u : V₁) (v : V₂) :
    ((graftTree H T₂ u v).lapMatrix R).permanent =
      (H.lapMatrix R).permanent * (T₂.lapMatrix R).permanent +
      lapMinorPerm R H {u} * (T₂.lapMatrix R).permanent +
      (H.lapMatrix R).permanent * lapMinorPerm R T₂ {v} +
      2 * lapMinorPerm R H {u} * lapMinorPerm R T₂ {v} := by
  classical
  let G := graftTree H T₂ u v
  have hadj_br : G.Adj (.inl u) (.inr v) := ⟨rfl, rfl⟩
  rw [permanent_lapMatrix_eq_deleteEdges G hadj_br]
  have hcyc_empty : cycleSubgraphsThroughEdge G (.inl u) (.inr v) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro C hC
    obtain ⟨hC_cyc, hC_adj⟩ := mem_cycleSubgraphsThroughEdge.mp hC
    have huC : (.inl u : V₁ ⊕ V₂) ∈ C.verts := C.edge_vert hC_adj
    have hvC : (.inr v : V₁ ⊕ V₂) ∈ C.verts := C.edge_vert (C.adj_symm hC_adj)
    let K := C.coe.deleteEdges {s(⟨.inl u, huC⟩, ⟨.inr v, hvC⟩)}
    have hsideK : ∀ {a b : C.verts}, K.Walk a b → a.1.isLeft = b.1.isLeft := by
      intro a b q
      induction q with
      | nil => rfl
      | @cons p₁ p₂ _ hstep _ ih =>
        obtain ⟨h1, h2⟩ := deleteEdges_adj.mp hstep
        have hGadj := C.adj_sub h1
        rcases hp₁ : p₁.1 with a₁ | b₁ <;> rcases hp₂ : p₂.1 with a₂ | b₂
        · rw [hp₂] at ih; exact ih
        · have hadj12 : a₁ = u ∧ b₂ = v := by simpa [hp₁, hp₂, G] using hGadj
          exfalso; apply h2
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          exact Or.inl ⟨Subtype.ext (hp₁.trans (congrArg Sum.inl hadj12.1)),
            Subtype.ext (hp₂.trans (congrArg Sum.inr hadj12.2))⟩
        · have hadj21 : b₁ = v ∧ a₂ = u := by simpa [hp₁, hp₂, G] using hGadj
          exfalso; apply h2
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          exact Or.inr ⟨Subtype.ext (hp₁.trans (congrArg Sum.inr hadj21.1)),
            Subtype.ext (hp₂.trans (congrArg Sum.inl hadj21.2))⟩
        · rw [hp₂] at ih; exact ih
    have hbr_C : C.coe.IsBridge s(⟨.inl u, huC⟩, ⟨.inr v, hvC⟩) :=
      isBridge_iff.mpr fun ⟨q⟩ ↦ by simpa using hsideK q
    let Comp := Finset.univ.filter fun x : C.verts ↦ K.Reachable ⟨.inl u, huC⟩ x
    have hnot_v : (⟨.inr v, hvC⟩ : C.verts) ∉ Comp := by
      simp only [Comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (isBridge_iff.mp hbr_C)
    have hncard_uK : (K.neighborSet ⟨.inl u, huC⟩).ncard = 1 := by
      have hset : C.coe.neighborSet ⟨.inl u, huC⟩ =
          insert ⟨.inr v, hvC⟩ (K.neighborSet ⟨.inl u, huC⟩) := by
        ext x
        simp only [mem_neighborSet, Set.mem_insert_iff, deleteEdges_adj, Set.mem_singleton_iff,
          Sym2.eq_iff, K]
        refine ⟨fun hux ↦ ?_, ?_⟩
        · by_cases hxv : x = ⟨.inr v, hvC⟩
          · exact Or.inl hxv
          · refine Or.inr ⟨hux, ?_⟩
            rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · exact hxv h2
            · exact Sum.inl_ne_inr (congrArg Subtype.val h1)
        · rintro (rfl | ⟨hux, _⟩)
          · exact hC_adj
          · exact hux
      have hv_not_K : (⟨.inr v, hvC⟩ : C.verts) ∉ K.neighborSet ⟨.inl u, huC⟩ := by
        simp [mem_neighborSet, deleteEdges_adj, K]
      have h2 := hC_cyc.ncard_neighborSet_eq_two ⟨.inl u, huC⟩
      rw [hset, Set.ncard_insert_of_notMem hv_not_K] at h2
      omega
    have hncard_otherK : ∀ x ∈ Comp, x ≠ ⟨.inl u, huC⟩ → (K.neighborSet x).ncard = 2 := by
      intro x hx hxu
      have hx_not_v : x ≠ ⟨.inr v, hvC⟩ := fun h ↦ hnot_v (h ▸ hx)
      have hset : K.neighborSet x = C.coe.neighborSet x := by
        ext y
        simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, K]
        refine ⟨fun h ↦ h.1, fun hxy ↦ ⟨hxy, ?_⟩⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hxu h1
        · exact hx_not_v h1
      rw [hset]
      exact hC_cyc.ncard_neighborSet_eq_two x
    have heven : Even (∑ x ∈ Comp, (K.neighborSet x).ncard) := by
      let E_comp := (Comp ×ˢ Comp).filter fun p : C.verts × C.verts ↦ K.Adj p.1 p.2
      have hsum_eq : (∑ x ∈ Comp, (K.neighborSet x).ncard) = E_comp.card := by
        have h1 : (∑ x ∈ Comp, (K.neighborSet x).ncard) =
            ∑ x ∈ Comp, (K.neighborFinset x).card := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Set.ncard_coe_finset]
          simp [coe_neighborFinset]
        rw [h1, ← Finset.card_sigma]
        refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
        · rintro ⟨x, y⟩ hp
          simp only [Finset.mem_sigma, mem_neighborFinset] at hp
          simp only [E_comp, Finset.mem_filter, Finset.mem_product, Comp, Finset.mem_filter,
            Finset.mem_univ, true_and] at hp ⊢
          exact ⟨⟨hp.1, hp.1.trans hp.2.reachable⟩, hp.2⟩
        · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
          cases h; rfl
        · rintro ⟨x, y⟩ hp
          simp only [E_comp, Finset.mem_filter, Finset.mem_product] at hp
          exact ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨hp.1.1, (mem_neighborFinset K x y).mpr hp.2⟩, rfl⟩
      rw [hsum_eq]
      let E_lt := E_comp.filter fun p : C.verts × C.verts ↦
        (Fintype.equivFin C.verts p.1).1 < (Fintype.equivFin C.verts p.2).1
      let E_gt := E_comp.filter fun p : C.verts × C.verts ↦
        (Fintype.equivFin C.verts p.2).1 < (Fintype.equivFin C.verts p.1).1
      have hpart : E_comp = E_lt ∪ E_gt := by
        ext ⟨x, y⟩
        simp only [E_comp, E_lt, E_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        have hne : x ≠ y := K.ne_of_adj h.2
        have hne_fin : (Fintype.equivFin C.verts x).1 ≠ (Fintype.equivFin C.verts y).1 :=
          fun heq ↦ hne ((Fintype.equivFin C.verts).injective (Fin.ext heq))
        rcases lt_or_gt_of_ne hne_fin with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
      have hdisj : Disjoint E_lt E_gt := by
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        have hlt := (Finset.mem_filter.mp h1).2
        have hgt := (Finset.mem_filter.mp h2).2
        omega
      have hcard_eq : E_lt.card = E_gt.card := by
        refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
        · rintro ⟨x, y⟩ hp
          simp only [E_lt, E_gt, E_comp, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, K.symm.symm _ _ hp.1.2⟩, hp.2⟩
        · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
          cases h; rfl
        · rintro ⟨x, y⟩ hp
          simp only [E_lt, E_gt, E_comp, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨(y, x), ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, K.symm.symm _ _ hp.1.2⟩, hp.2⟩, rfl⟩
      rw [hpart, Finset.card_union_of_disjoint hdisj, hcard_eq, ← two_mul]
      exact even_two_mul _
    have hu_comp : (⟨.inl u, huC⟩ : C.verts) ∈ Comp := by
      simp [Comp]
    rw [← Finset.add_sum_erase _ _ hu_comp, hncard_uK] at heven
    have hsum_even : Even (∑ x ∈ Comp.erase ⟨.inl u, huC⟩, (K.neighborSet x).ncard) := by
      refine Finset.even_sum (s := Comp.erase ⟨.inl u, huC⟩)
        (f := fun x ↦ (K.neighborSet x).ncard) fun x hx ↦ ?_
      rw [Finset.mem_erase] at hx
      rw [hncard_otherK x hx.2 hx.1]
      exact even_two
    obtain ⟨m, hm⟩ := hsum_even
    rw [hm] at heven
    obtain ⟨k, hk⟩ := heven
    omega
  rw [hcyc_empty, Finset.sum_empty, mul_zero, add_zero]
  let G' := G.deleteEdges {s(.inl u, .inr v)}
  have hdeg1 : ∀ a : V₁, G'.degree (.inl a) = H.degree a := by
    intro a
    rw [← card_neighborFinset_eq_degree G' (.inl a), ← card_neighborFinset_eq_degree H a]
    refine Finset.card_bij (fun (x : V₁ ⊕ V₂) _ ↦ match x with | .inl y => y | .inr _ => u) ?_ ?_ ?_
    · rintro (y | b) hx
      · simp only [mem_neighborFinset, deleteEdges_adj, G'] at hx
        exact (mem_neighborFinset H a y).mpr hx.1
      · simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, G'] at hx
        exact absurd hx.1 hx.2
    · rintro (y₁ | b₁) hx₁ (y₂ | b₂) hx₂ heq
      · exact congrArg Sum.inl heq
      · exfalso
        simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, G'] at hx₂
        exact hx₂.2 hx₂.1
      · exfalso
        simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, G'] at hx₁
        exact hx₁.2 hx₁.1
      · exfalso
        simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, G'] at hx₁
        exact hx₁.2 hx₁.1
    · intro y hy
      refine ⟨.inl y, (mem_neighborFinset G' (.inl a) (.inl y)).mpr
        (deleteEdges_adj.mpr ⟨(mem_neighborFinset H a y).mp hy, ?_⟩), rfl⟩
      simp
  have hdeg2 : ∀ b : V₂, G'.degree (.inr b) = T₂.degree b := by
    intro b
    rw [← card_neighborFinset_eq_degree G' (.inr b), ← card_neighborFinset_eq_degree T₂ b]
    refine Finset.card_bij (fun (x : V₁ ⊕ V₂) _ ↦ match x with | .inr y => y | .inl _ => v) ?_ ?_ ?_
    · rintro (a | y) hx
      · simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_or, G'] at hx
        exact absurd hx.1 hx.2
      · simp only [mem_neighborFinset, deleteEdges_adj, G'] at hx
        exact (mem_neighborFinset T₂ b y).mpr hx.1
    · rintro (a₁ | y₁) hx₁ (a₂ | y₂) hx₂ heq
      · exfalso
        simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_or, G'] at hx₁
        exact hx₁.2 hx₁.1
      · exfalso
        simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_or, G'] at hx₁
        exact hx₁.2 hx₁.1
      · exfalso
        simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_or, G'] at hx₂
        exact hx₂.2 hx₂.1
      · exact congrArg Sum.inr heq
    · intro y hy
      refine ⟨.inr y, (mem_neighborFinset G' (.inr b) (.inr y)).mpr
        (deleteEdges_adj.mpr ⟨(mem_neighborFinset T₂ b y).mp hy, ?_⟩), rfl⟩
      simp
  have hblock : ∀ (S₁ : Set V₁) (S₂ : Set V₂),
      lapMinorPerm R G' ((Sum.inl '' S₁) ∪ (Sum.inr '' S₂)) =
        lapMinorPerm R H S₁ * lapMinorPerm R T₂ S₂ := by
    intro S₁ S₂
    rw [lapMinorPerm_eq_permanent, lapMinorPerm_eq_permanent, lapMinorPerm_eq_permanent]
    let eSub : {x : V₁ ⊕ V₂ // x ∉ (Sum.inl '' S₁) ∪ (Sum.inr '' S₂)} ≃
        {x : V₁ // x ∉ S₁} ⊕ {y : V₂ // y ∉ S₂} :=
      { toFun := fun x ↦ match hx : x.1 with
          | .inl a => .inl ⟨a, fun h ↦ x.2 (Or.inl ⟨a, h, hx.symm⟩)⟩
          | .inr b => .inr ⟨b, fun h ↦ x.2 (Or.inr ⟨b, h, hx.symm⟩)⟩
        invFun := fun x ↦ match x with
          | .inl a => ⟨.inl a.1, by
              rintro (⟨_, h, h1⟩ | ⟨_, _, h1⟩)
              · exact a.2 (Sum.inl.inj h1 ▸ h)
              · exact Sum.inr_ne_inl h1⟩
          | .inr b => ⟨.inr b.1, by
              rintro (⟨_, _, h1⟩ | ⟨_, h, h1⟩)
              · exact Sum.inl_ne_inr h1
              · exact b.2 (Sum.inr.inj h1 ▸ h)⟩
        left_inv := fun x ↦ by rcases x with ⟨a | b, hx⟩ <;> rfl
        right_inv := fun x ↦ by rcases x with a | b <;> rfl }
    rw [Matrix.permanent, Matrix.permanent, Matrix.permanent]
    have hsum_reindex :
        (∑ σ : Perm {x : V₁ ⊕ V₂ // x ∉ (Sum.inl '' S₁) ∪ (Sum.inr '' S₂)},
          ∏ i, lapMinor R G' ((Sum.inl '' S₁) ∪ (Sum.inr '' S₂)) (σ i) i) =
        ∑ σ : Perm ({x : V₁ // x ∉ S₁} ⊕ {y : V₂ // y ∉ S₂}),
          ∏ x, lapMinor R G' ((Sum.inl '' S₁) ∪ (Sum.inr '' S₂))
            (eSub.symm x) (eSub.symm (σ x)) := by
      refine Fintype.sum_bijective (Equiv.permCongr eSub) (Equiv.bijective _) _ _ fun σ ↦ ?_
      refine Fintype.prod_bijective eSub (Equiv.bijective _) _ _ fun x ↦ ?_
      rw [lapMinor_apply, lapMinor_apply]
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      by_cases hσx : σ x = x
      · simp [hσx]
      · have hne : (σ x).1 ≠ x.1 := fun h ↦ hσx (Subtype.ext h)
        simp [hne, hne.symm, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
          G'.adj_comm]
    rw [hsum_reindex]
    let P_pres := Finset.univ.filter
      fun σ : Perm ({x : V₁ // x ∉ S₁} ⊕ {y : V₂ // y ∉ S₂}) ↦
        ∀ x : {x : V₁ // x ∉ S₁}, (σ (.inl x)).isLeft
    have hsum_pres :
        (∑ σ : Perm ({x : V₁ // x ∉ S₁} ⊕ {y : V₂ // y ∉ S₂}),
          ∏ x, lapMinor R G' ((Sum.inl '' S₁) ∪ (Sum.inr '' S₂))
            (eSub.symm x) (eSub.symm (σ x))) =
        ∑ σ ∈ P_pres,
          ∏ x, lapMinor R G' ((Sum.inl '' S₁) ∪ (Sum.inr '' S₂))
            (eSub.symm x) (eSub.symm (σ x)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hp : ∀ x : {x : V₁ // x ∉ S₁}, (σ (.inl x)).isLeft
      · simp [hp]
      · simp only [hp, ↓reduceIte]
        push Not at hp
        obtain ⟨x, hx⟩ := hp
        refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl x)) ?_
        rw [lapMinor_apply]
        rcases hσx : σ (.inl x) with a | b
        · simp [hσx] at hx
        · dsimp only [G']
          simp [eSub, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
            deleteEdges_adj, G]
    rw [hsum_pres]
    let eProd : Perm {x : V₁ // x ∉ S₁} × Perm {y : V₂ // y ∉ S₂} ≃ P_pres :=
      { toFun := fun p ↦
          ⟨{ toFun := Sum.map p.1 p.2
             invFun := Sum.map p.1.symm p.2.symm
             left_inv := fun x ↦ by rcases x with a | b <;> simp
             right_inv := fun x ↦ by rcases x with a | b <;> simp },
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩⟩
        invFun := fun σ ↦
          have hp := (Finset.mem_filter.mp σ.2).2
          let s := permSplitSubtypeLocal
            (fun x : {x : V₁ // x ∉ S₁} ⊕ {y : V₂ // y ∉ S₂} ↦ x.isLeft)
            ⟨σ.1, fun | .inl a, _ => hp a | .inr _, h => by simp at h⟩
          let eL : {x : {x : V₁ // x ∉ S₁} ⊕ {y : V₂ // y ∉ S₂} // x.isLeft} ≃
              {x : V₁ // x ∉ S₁} :=
            ⟨fun | ⟨.inl a, _⟩ => a | ⟨.inr _, hx⟩ => by simp at hx,
             fun a ↦ ⟨.inl a, rfl⟩,
             fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, hx⟩ => by simp at hx,
             fun _ ↦ rfl⟩
          let eR : {x : {x : V₁ // x ∉ S₁} ⊕ {y : V₂ // y ∉ S₂} // ¬ x.isLeft} ≃
              {y : V₂ // y ∉ S₂} :=
            ⟨fun | ⟨.inr b, _⟩ => b | ⟨.inl _, hx⟩ => by simp at hx,
             fun b ↦ ⟨.inr b, by simp⟩,
             fun | ⟨.inr _, _⟩ => rfl | ⟨.inl _, hx⟩ => by simp at hx,
             fun _ ↦ rfl⟩
          (Equiv.permCongr eL s.1, Equiv.permCongr eR s.2)
        left_inv := fun p ↦ by
          ext a
          · simp [permSplitSubtypeLocal, Equiv.permCongr_apply]
          · simp [permSplitSubtypeLocal, Equiv.permCongr_apply]
        right_inv := fun σ ↦ by
          have hp := (Finset.mem_filter.mp σ.2).2
          ext (a | b)
          · simp only [Equiv.coe_fn_mk, Sum.map_inl, Equiv.permCongr_apply, permSplitSubtypeLocal]
            rcases h : σ.1 (.inl a) with a' | b'
            · simp [h]
            · have := hp a; simp [h] at this
          · simp only [Equiv.coe_fn_mk, Sum.map_inr, Equiv.permCongr_apply, permSplitSubtypeLocal]
            rcases h : σ.1 (.inr b) with a' | b'
            · exfalso
              have hleft : ∀ x : {x : V₁ // x ∉ S₁},
                  ∃ y : {x : V₁ // x ∉ S₁}, σ.1 (.inl x) = .inl y := by
                intro x
                rcases hx : σ.1 (.inl x) with y | _
                · exact ⟨y, rfl⟩
                · have := hp x; simp [hx] at this
              let f : {x : V₁ // x ∉ S₁} → {x : V₁ // x ∉ S₁} := fun x ↦ (hleft x).choose
              have hf_spec : ∀ x, σ.1 (.inl x) = .inl (f x) := fun x ↦ (hleft x).choose_spec
              have hfbij := (Fintype.bijective_iff_injective_and_card f).mpr
                ⟨fun x y hxy ↦ Sum.inl.inj (σ.1.injective ((hf_spec x).trans
                  ((congrArg Sum.inl hxy).trans (hf_spec y).symm))), rfl⟩
              obtain ⟨z, hz⟩ := hfbij.2 a'
              exact Sum.inl_ne_inr (σ.1.injective
                ((hf_spec z).trans ((congrArg Sum.inl hz).trans h.symm)))
            · simp [h] }
    rw [← Finset.sum_coe_sort P_pres,
      ← Fintype.sum_equiv eProd _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [lapMinor_apply, lapMinor_apply]
      simp only [eProd, eSub, Equiv.coe_fn_mk, Sum.map_inl]
      by_cases hτ : τ₁ a = a
      · simp [hτ, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hdeg1]
      · have hne : (τ₁ a).1 ≠ a.1 := fun h ↦ hτ (Subtype.ext h)
        simp [hne, hne.symm, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
          G', deleteEdges_adj, G, graftTree_adj_inl_inl, H.adj_comm]
    · refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [lapMinor_apply, lapMinor_apply]
      simp only [eProd, eSub, Equiv.coe_fn_mk, Sum.map_inr]
      by_cases hτ : τ₂ b = b
      · simp [hτ, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hdeg2]
      · have hne : (τ₂ b).1 ≠ b.1 := fun h ↦ hτ (Subtype.ext h)
        simp [hne, hne.symm, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
          G', deleteEdges_adj, G, graftTree_adj_inr_inr, T₂.adj_comm]
  have h1 := hblock ∅ ∅
  simp only [Set.image_empty, Set.union_empty, lapMinorPerm_empty] at h1
  have h2 := hblock ∅ {v}
  simp only [Set.image_empty, Set.image_singleton, Set.empty_union, lapMinorPerm_empty] at h2
  have h3 := hblock {u} ∅
  simp only [Set.image_empty, Set.image_singleton, Set.union_empty, lapMinorPerm_empty] at h3
  have h4 := hblock {u} {v}
  simp only [Set.image_singleton, Set.union_singleton, Set.pair_comm (Sum.inr v) (Sum.inl u)] at h4
  have h4G : lapMinorPerm R G {.inl u, .inr v} = lapMinorPerm R G' {.inl u, .inr v} := by
    rw [lapMinorPerm_eq_permanent, lapMinorPerm_eq_permanent]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
    rw [lapMinor_apply, lapMinor_apply]
    have hxu : x.1 ≠ .inl u := fun h ↦ x.2 (by rw [h]; exact Set.mem_insert _ _)
    have hxv : x.1 ≠ .inr v := fun h ↦
      x.2 (by rw [h]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    by_cases hσ : σ x = x
    · rcases hx : x.1 with a | b
      · have hau : a ≠ u := fun h ↦ hxu (hx.trans (congrArg Sum.inl h))
        have hdegGa : G.degree (.inl a) = H.degree a := by
          rw [← card_neighborFinset_eq_degree G (.inl a), ← card_neighborFinset_eq_degree H a]
          refine Finset.card_bij (fun (z : V₁ ⊕ V₂) _ ↦ match z with | .inl y => y | .inr _ => u)
            ?_ ?_ ?_
          · rintro (y | c) hz
            · simpa [mem_neighborFinset, G] using hz
            · simp [mem_neighborFinset, G, hau] at hz
          · rintro (y₁ | c₁) hz₁ (y₂ | c₂) hz₂ heq
            · exact congrArg Sum.inl heq
            · simp [mem_neighborFinset, G, hau] at hz₂
            · simp [mem_neighborFinset, G, hau] at hz₁
            · simp [mem_neighborFinset, G, hau] at hz₁
          · intro y hy
            exact ⟨.inl y, by simpa [mem_neighborFinset, G] using hy, rfl⟩
        simp [hσ, hx, hdegGa, hdeg1, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix]
      · have hbv : b ≠ v := fun h ↦ hxv (hx.trans (congrArg Sum.inr h))
        have hdegGb : G.degree (.inr b) = T₂.degree b := by
          rw [← card_neighborFinset_eq_degree G (.inr b), ← card_neighborFinset_eq_degree T₂ b]
          refine Finset.card_bij (fun (z : V₁ ⊕ V₂) _ ↦ match z with | .inr y => y | .inl _ => v)
            ?_ ?_ ?_
          · rintro (c | y) hz
            · simp [mem_neighborFinset, G, hbv] at hz
            · simpa [mem_neighborFinset, G] using hz
          · rintro (c₁ | y₁) hz₁ (c₂ | y₂) hz₂ heq
            · simp [mem_neighborFinset, G, hbv] at hz₁
            · simp [mem_neighborFinset, G, hbv] at hz₁
            · simp [mem_neighborFinset, G, hbv] at hz₂
            · exact congrArg Sum.inr heq
          · intro y hy
            exact ⟨.inr y, by simpa [mem_neighborFinset, G] using hy, rfl⟩
        simp [hσ, hx, hdegGb, hdeg2, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix]
    · have hne : (σ x).1 ≠ x.1 := fun h ↦ hσ (Subtype.ext h)
      simp [hne, hxu, hxv, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        G', deleteEdges_adj]
  rw [h1, h2, h3, h4G, h4]
  ring

end DeletionExpansions

end Papers.arxiv_2402_15669
