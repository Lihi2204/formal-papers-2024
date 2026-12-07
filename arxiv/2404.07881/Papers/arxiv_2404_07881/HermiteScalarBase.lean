module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.HermiteVectorBase
public import Papers.arxiv_2404_07881.ScalarReduction
public import Papers.arxiv_2404_07881.ForestDecomposition
public import Papers.arxiv_2404_07881.Hermite

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Perm

/-!
# Base Combinatorics for Scalar Hermite Classification (`lem:Ztau-hermite`)

Provides the multiplicity-1 forest embedding reduction and two-factor scalar intersection pattern
constructions used by `HermiteScalar.lean` to prove the scalar part of Lemma `lem:Ztau-hermite`
from Jones and Pesenti, *"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`).
-/

public section

namespace Papers.arxiv_2404_07881

open scoped BigOperators
open Polynomial

/-! ### Section 1: Multiplicity-1 Forest Embedding Reduction -/

/-- If a scalar diagram `γ` is order-1 (`γ.combExponent = c + c_I`) and its multiplicity-1 edges
equal the image of an unlabeled forest `τ` under an injective vertex map `ι`, then
`n^{-(c+c_I)/2} Z_γ ≃_∞ n^{-c(τ)/2} Z_τ`. -/
theorem ScalarDiagram.eqInf_of_multOne_embedding (γ τ : ScalarDiagram)
    (hγ_exp : γ.combExponent = (γ.numComponents + γ.numIsolatedComponents : ℤ))
    (hτ_for : τ.IsForest)
    (ι : Fin τ.numVerts ↪ Fin γ.numVerts)
    (hιE : multOneEdges γ.edges1 = τ.edges1.map (Sym2.map ι)) :
    ScalarDiagramEqInf
      (fun n A ↦ (n : ℝ) ^ (-((γ.numComponents + γ.numIsolatedComponents : ℕ) : ℝ) / 2) *
        γ.evalScalar A)
      (fun n A ↦ (n : ℝ) ^ (-(τ.numComponents : ℝ) / 2) * τ.evalScalar A) := by
  classical
  suffices h : ∀ k : ℕ, ∀ (β : ScalarDiagram), β.numVerts = k →
      β.combExponent = (β.numComponents + β.numIsolatedComponents : ℤ) →
      ∀ (ι : Fin τ.numVerts ↪ Fin β.numVerts),
        multOneEdges β.edges1 = τ.edges1.map (Sym2.map ι) →
        ScalarDiagramEqInf
          (fun n A ↦ (n : ℝ) ^ (-((β.numComponents + β.numIsolatedComponents : ℕ) : ℝ) / 2) *
            β.evalScalar A)
          (fun n A ↦ (n : ℝ) ^ (-(τ.numComponents : ℝ) / 2) * τ.evalScalar A) from
    h γ.numVerts γ rfl hγ_exp ι hιE
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro β hk hβ_exp ι hιE
    by_cases hbase : β.IsForest ∧ β.numIsolatedComponents = 0
    · have hE1_eq : β.edges1 = τ.edges1.map (Sym2.map ι) := by
        rw [← multOneEdges_of_nodup hbase.1.1.2.1, hιE]
      have hsurj : Function.Surjective ι := by
        intro v
        obtain ⟨e, he, hve⟩ := β.no_isolated v
        have he1 : e ∈ β.edges1 := by
          rcases Multiset.mem_add.mp he with h1 | h2
          · exact h1
          · rw [hbase.1.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
        rw [hE1_eq] at he1
        obtain ⟨e₀, _, rfl⟩ := Multiset.mem_map.mp he1
        obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hve
        exact ⟨x, rfl⟩
      let φ : ScalarDiagram.Iso τ β :=
        { toEquiv := Equiv.ofBijective ι ⟨ι.injective, hsurj⟩
          map_edges1 := hE1_eq.symm
          map_edges2 := by simp [hτ_for.1.1, hbase.1.1.1] }
      have hc_eq : τ.numComponents = β.numComponents := φ.numComponents_eq
      have heq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
          (n : ℝ) ^ (-((β.numComponents + β.numIsolatedComponents : ℕ) : ℝ) / 2) *
            β.evalScalar A) =
          (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
            (n : ℝ) ^ (-(τ.numComponents : ℝ) / 2) * τ.evalScalar A) := by
        funext n A
        rw [hbase.2, add_zero, ← hc_eq, φ.evalScalar_eq A]
      rw [heq]; exact ScalarDiagramEqInf.refl _
    · have hcond : β.IsOrderOneConditions :=
        (ScalarDiagram.combExponent_eq_components_iff β).mp hβ_exp
      rcases ScalarDiagram.exists_hanging_or_isolated_of_orderOne hcond hbase with
        ⟨u, w, hhang⟩ | ⟨u, w, hiso⟩
      · let β₀ := β.removeHangingDoubleEdge u w hhang
        have hpos : 0 < β.numVerts - 1 := by
          have : 1 < β.numVerts := by simpa using Fintype.one_lt_card_iff.mpr ⟨u, w, hhang.1⟩
          omega
        have hnum : β₀.numVerts < k := by
          have h1 := β.removeHangingDoubleEdge_numVerts hhang
          dsimp only [β₀] at h1 ⊢; omega
        have hc : β₀.numComponents = β.numComponents :=
          β.removeHangingDoubleEdge_numComponents hhang
        have hcI : β₀.numIsolatedComponents = β.numIsolatedComponents :=
          β.removeHangingDoubleEdge_numIsolatedComponents hhang
        have hβ₀_exp : β₀.combExponent = (β₀.numComponents + β₀.numIsolatedComponents : ℤ) := by
          dsimp only [ScalarDiagram.combExponent_eq, β₀] at *
          have hV := β.removeHangingDoubleEdge_numVerts hhang
          have hE := β.removeHangingDoubleEdge_edgeWeight hhang
          have hI := β.removeHangingDoubleEdge_isolatedSet_card hhang
          omega
        have hw_not_mem : ∀ x : Fin τ.numVerts, ι x ≠ w := by
          intro x hx
          obtain ⟨e, he, hxe⟩ := τ.no_isolated x
          have he1 : e ∈ τ.edges1 := by
            rcases Multiset.mem_add.mp he with h1 | h2
            · exact h1
            · rw [hτ_for.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
          have hm1 : e.map ι ∈ multOneEdges β.edges1 := by
            rw [hιE]; exact Multiset.mem_map_of_mem _ he1
          have hmemβ : e.map ι ∈ β.edges1 := (Multiset.mem_filter.mp hm1).1
          have hcnt1 : β.edges1.count (e.map ι) = 1 := (Multiset.mem_filter.mp hm1).2
          have hw_in : w ∈ e.map ι := Sym2.mem_map.mpr ⟨x, hxe, hx⟩
          have heq_uw := hhang.2.2.1 (e.map ι) hmemβ hw_in
          rw [heq_uw, hhang.2.1] at hcnt1
          omega
        have hcard : Fintype.card { v : Fin β.numVerts // v ≠ w } = β.numVerts - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        let eDel : { v : Fin β.numVerts // v ≠ w } ≃ Fin (β.numVerts - 1) :=
          Fintype.equivFinOfCardEq hcard
        let mapV : Fin β.numVerts → Fin (β.numVerts - 1) :=
          fun v ↦ if hv : v = w then ⟨0, hpos⟩ else eDel ⟨v, hv⟩
        let ι' : Fin τ.numVerts ↪ Fin β₀.numVerts :=
          ⟨fun x ↦ eDel ⟨ι x, hw_not_mem x⟩, fun x₁ x₂ h ↦
            ι.injective (congrArg Subtype.val (eDel.injective h))⟩
        have hι'_E : multOneEdges β₀.edges1 = τ.edges1.map (Sym2.map ι') := by
          let rem1 := (β.edges1.erase s(u, w)).erase s(u, w)
          have hrem_no_w : ∀ e ∈ rem1, w ∉ e := by
            intro e he hw_in
            have he_orig : e ∈ β.edges1 :=
              Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase he)
            have heq_uw : e = s(u, w) := hhang.2.2.1 e he_orig hw_in
            subst heq_uw
            have hcnt0 : rem1.count s(u, w) = 0 := by
              dsimp only [rem1]
              rw [Multiset.count_erase_self, Multiset.count_erase_self, hhang.2.1]
            exact absurd (Multiset.count_pos.mpr he) (by omega)
          have hinj_rem : Set.InjOn (Sym2.map mapV) { e | e ∈ rem1 } := by
            intro e₁ he₁ e₂ he₂ hEq
            induction e₁ using Sym2.ind with | _ a₁ b₁ =>
            induction e₂ using Sym2.ind with | _ a₂ b₂ =>
            have ha₁ : a₁ ≠ w := fun h ↦ hrem_no_w _ he₁ (h ▸ Sym2.mem_mk_left _ _)
            have hb₁ : b₁ ≠ w := fun h ↦ hrem_no_w _ he₁ (h ▸ Sym2.mem_mk_right _ _)
            have ha₂ : a₂ ≠ w := fun h ↦ hrem_no_w _ he₂ (h ▸ Sym2.mem_mk_left _ _)
            have hb₂ : b₂ ≠ w := fun h ↦ hrem_no_w _ he₂ (h ▸ Sym2.mem_mk_right _ _)
            simp only [Sym2.map_mk, mapV, dite_eq_right ha₁, dite_eq_right hb₁,
              dite_eq_right ha₂, dite_eq_right hb₂] at hEq
            rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have := congrArg Subtype.val (eDel.injective h1)
              have := congrArg Subtype.val (eDel.injective h2)
              simp_all
            · have := congrArg Subtype.val (eDel.injective h1)
              have := congrArg Subtype.val (eDel.injective h2)
              simp_all [Sym2.eq_swap]
          change multOneEdges (rem1.map (Sym2.map mapV)) = _
          rw [multOneEdges_map_injOn rem1 mapV hinj_rem,
            multOneEdges_erase_double β.edges1 s(u, w) hhang.2.1, hιE, Multiset.map_map]
          refine Multiset.map_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with | _ x y =>
          simp only [Function.comp_apply, Sym2.map_mk, mapV,
            dite_eq_right (hw_not_mem x), dite_eq_right (hw_not_mem y)]
          rfl
        have hstep : ScalarDiagramEqInf
            (fun n A ↦ (n : ℝ) ^ (-((β.numComponents + β.numIsolatedComponents : ℕ) : ℝ) / 2) *
              β.evalScalar A)
            (fun n A ↦ (n : ℝ) ^ (-((β₀.numComponents + β₀.numIsolatedComponents : ℕ) : ℝ) / 2) *
              β₀.evalScalar A) := by
          rw [hc, hcI]
          exact β.remove_double_edge_eqInf
            ⟨β.numComponents + β.numIsolatedComponents, coeffDecayHalf_pow_neg_half _, by omega⟩
            hhang
        exact ScalarDiagramEqInf.trans hstep (ih β₀.numVerts hnum β₀ rfl hβ₀_exp ι' hι'_E)
      · let β₀ := β.removeIsolatedDoubleEdge u w hiso
        have h2le : 2 ≤ β.numVerts := by
          have : 1 < β.numVerts := by simpa using Fintype.one_lt_card_iff.mpr ⟨u, w, hiso.1⟩
          omega
        have hnum : β₀.numVerts < k := by dsimp only [β₀]; omega
        have hc : β₀.numComponents + 1 = β.numComponents :=
          β.removeIsolatedDoubleEdge_numComponents hiso
        have hcI : β₀.numIsolatedComponents + 1 = β.numIsolatedComponents :=
          β.removeIsolatedDoubleEdge_numIsolatedComponents hiso
        have hβ₀_exp : β₀.combExponent = (β₀.numComponents + β₀.numIsolatedComponents : ℤ) := by
          have hexp := β.removeIsolatedDoubleEdge_combExponent hiso
          change β₀.combExponent = β.combExponent - 2 at hexp
          omega
        have huw_not_mem : ∀ x : Fin τ.numVerts, ι x ≠ u ∧ ι x ≠ w := by
          intro x
          obtain ⟨e, he, hxe⟩ := τ.no_isolated x
          have he1 : e ∈ τ.edges1 := by
            rcases Multiset.mem_add.mp he with h1 | h2
            · exact h1
            · rw [hτ_for.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
          have hm1 : e.map ι ∈ multOneEdges β.edges1 := by
            rw [hιE]; exact Multiset.mem_map_of_mem _ he1
          have hmemβ : e.map ι ∈ β.edges1 := (Multiset.mem_filter.mp hm1).1
          have hcnt1 : β.edges1.count (e.map ι) = 1 := (Multiset.mem_filter.mp hm1).2
          constructor
          · intro hxu
            have heq := hiso.2.2.1 (e.map ι) hmemβ (Or.inl (Sym2.mem_map.mpr ⟨x, hxe, hxu⟩))
            rw [heq, hiso.2.1] at hcnt1; omega
          · intro hxw
            have heq := hiso.2.2.1 (e.map ι) hmemβ (Or.inr (Sym2.mem_map.mpr ⟨x, hxe, hxw⟩))
            rw [heq, hiso.2.1] at hcnt1; omega
        have hι'_ex : ∃ ι' : Fin τ.numVerts ↪ Fin β₀.numVerts,
            multOneEdges β₀.edges1 = τ.edges1.map (Sym2.map ι') := by
          by_cases hpos : 0 < β.numVerts - 2
          · have hcard : Fintype.card { v : Fin β.numVerts // v ≠ u ∧ v ≠ w } = β.numVerts - 2 := by
              have hfin : Fintype.card { v : Fin β.numVerts // v ≠ u ∧ v ≠ w } =
                  (Finset.univ \ {u, w} : Finset (Fin β.numVerts)).card := by
                rw [← Fintype.card_coe]
                refine Fintype.card_congr
                  { toFun := fun v ↦ ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                      simp [Finset.mem_insert, Finset.mem_singleton, v.2.1, v.2.2]⟩⟩
                    invFun := fun v ↦ ⟨v.1, by
                      have hv := (Finset.mem_sdiff.mp v.2).2
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
                      exact hv⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl }
              rw [hfin, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
                Finset.card_pair hiso.1]
            let eDel : { v : Fin β.numVerts // v ≠ u ∧ v ≠ w } ≃ Fin (β.numVerts - 2) :=
              Fintype.equivFinOfCardEq hcard
            let mapV' : Fin β.numVerts → Fin (β.numVerts - 2) :=
              fun v ↦ if hv : v ≠ u ∧ v ≠ w then eDel ⟨v, hv⟩ else ⟨0, hpos⟩
            let ι' : Fin τ.numVerts ↪ Fin β₀.numVerts :=
              ⟨fun x ↦ eDel ⟨ι x, huw_not_mem x⟩, fun x₁ x₂ h ↦
                ι.injective (congrArg Subtype.val (eDel.injective h))⟩
            refine ⟨ι', ?_⟩
            let rem1 := (β.edges1.erase s(u, w)).erase s(u, w)
            have hrem_no_uw : ∀ e ∈ rem1, u ∉ e ∧ w ∉ e := by
              intro e he
              have he_orig : e ∈ β.edges1 :=
                Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase he)
              have hne : e ≠ s(u, w) := by
                intro hEq; subst hEq
                have hcnt0 : rem1.count s(u, w) = 0 := by
                  dsimp only [rem1]
                  rw [Multiset.count_erase_self, Multiset.count_erase_self, hiso.2.1]
                exact absurd (Multiset.count_pos.mpr he) (by omega)
              exact ⟨fun hu_in ↦ hne (hiso.2.2.1 e he_orig (Or.inl hu_in)),
                fun hw_in ↦ hne (hiso.2.2.1 e he_orig (Or.inr hw_in))⟩
            have hinj_rem : Set.InjOn (Sym2.map mapV') { e | e ∈ rem1 } := by
              intro e₁ he₁ e₂ he₂ hEq
              induction e₁ using Sym2.ind with | _ a₁ b₁ =>
              induction e₂ using Sym2.ind with | _ a₂ b₂ =>
              have ha₁ : a₁ ≠ u ∧ a₁ ≠ w :=
                ⟨fun h ↦ (hrem_no_uw _ he₁).1 (h ▸ Sym2.mem_mk_left _ _),
                 fun h ↦ (hrem_no_uw _ he₁).2 (h ▸ Sym2.mem_mk_left _ _)⟩
              have hb₁ : b₁ ≠ u ∧ b₁ ≠ w :=
                ⟨fun h ↦ (hrem_no_uw _ he₁).1 (h ▸ Sym2.mem_mk_right _ _),
                 fun h ↦ (hrem_no_uw _ he₁).2 (h ▸ Sym2.mem_mk_right _ _)⟩
              have ha₂ : a₂ ≠ u ∧ a₂ ≠ w :=
                ⟨fun h ↦ (hrem_no_uw _ he₂).1 (h ▸ Sym2.mem_mk_left _ _),
                 fun h ↦ (hrem_no_uw _ he₂).2 (h ▸ Sym2.mem_mk_left _ _)⟩
              have hb₂ : b₂ ≠ u ∧ b₂ ≠ w :=
                ⟨fun h ↦ (hrem_no_uw _ he₂).1 (h ▸ Sym2.mem_mk_right _ _),
                 fun h ↦ (hrem_no_uw _ he₂).2 (h ▸ Sym2.mem_mk_right _ _)⟩
              simp only [Sym2.map_mk, mapV', dite_eq_left ha₁, dite_eq_left hb₁,
                dite_eq_left ha₂, dite_eq_left hb₂] at hEq
              rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := congrArg Subtype.val (eDel.injective h1)
                have := congrArg Subtype.val (eDel.injective h2)
                simp_all
              · have := congrArg Subtype.val (eDel.injective h1)
                have := congrArg Subtype.val (eDel.injective h2)
                simp_all [Sym2.eq_swap]
            have hE1 : β₀.edges1 = rem1.map (Sym2.map mapV') := by
              change (if hne : 0 < β.numVerts - 2 then _ else 0) = _
              rw [dite_eq_left hpos]
            rw [hE1, multOneEdges_map_injOn rem1 mapV' hinj_rem,
              multOneEdges_erase_double β.edges1 s(u, w) hiso.2.1, hιE, Multiset.map_map]
            refine Multiset.map_congr rfl fun e _ ↦ ?_
            induction e using Sym2.ind with | _ x y =>
            simp only [Function.comp_apply, Sym2.map_mk, mapV',
              dite_eq_left (huw_not_mem x), dite_eq_left (huw_not_mem y)]
            rfl
          · have hτ0 : τ.numVerts = 0 := by
              by_contra hne0
              have x : Fin τ.numVerts := ⟨0, Nat.pos_of_ne_zero hne0⟩
              have h3 : 3 ≤ β.numVerts := by
                have hsub : ({u, w, ι x} : Finset (Fin β.numVerts)).card ≤ β.numVerts := by
                  simpa using Finset.card_le_univ ({u, w, ι x} : Finset (Fin β.numVerts))
                have hne_ux : u ≠ ι x := (huw_not_mem x).1.symm
                have hne_wx : w ≠ ι x := (huw_not_mem x).2.symm
                rw [Finset.card_insert_of_notMem (by simp [hiso.1, hne_ux]),
                  Finset.card_insert_of_notMem (by simp [hne_wx]), Finset.card_singleton] at hsub
                omega
              omega
            have hβ0_eq : β₀.numVerts = 0 := by dsimp only [β₀]; omega
            refine ⟨⟨fun x ↦ Fin.elim0 (Fin.cast hτ0 x),
              fun x ↦ Fin.elim0 (Fin.cast hτ0 x)⟩, ?_⟩
            have hE1_0 : β₀.edges1 = 0 := by
              change (if hne : 0 < β.numVerts - 2 then _ else 0) = 0
              rw [dite_eq_right hpos]
            have hτE1_0 : τ.edges1 = 0 := by
              rw [Multiset.eq_zero_iff_forall_notMem]
              intro e _
              induction e using Sym2.ind with | _ x _ => exact Fin.elim0 (Fin.cast hτ0 x)
            rw [hE1_0, hτE1_0]; simp [multOneEdges_eq]
        obtain ⟨ι', hι'_E⟩ := hι'_ex
        let m₀ : ℕ := β₀.numComponents + β₀.numIsolatedComponents
        have hm_eq : β.numComponents + β.numIsolatedComponents = m₀ + 2 := by
          dsimp only [m₀]; omega
        have hstep_raw : ScalarDiagramEqInf
            (fun n A ↦ ((n : ℝ) ^ (-(m₀ : ℝ) / 2) * (n : ℝ)⁻¹) * β.evalScalar A)
            (fun n A ↦ (n : ℝ) ^ (-(m₀ : ℝ) / 2) * β₀.evalScalar A) :=
          β.remove_isolated_double_edge_eqInf
            ⟨m₀, coeffDecayHalf_pow_neg_half m₀, by omega⟩ hiso
        have hstep : ScalarDiagramEqInf
            (fun n A ↦ (n : ℝ) ^ (-((β.numComponents + β.numIsolatedComponents : ℕ) : ℝ) / 2) *
              β.evalScalar A)
            (fun n A ↦ (n : ℝ) ^ (-((β₀.numComponents + β₀.numIsolatedComponents : ℕ) : ℝ) / 2) *
              β₀.evalScalar A) := by
          obtain ⟨L, hL, heq⟩ := hstep_raw
          refine ⟨L, hL, fun n hn A hA ↦ ?_⟩
          dsimp only
          have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hpow : (n : ℝ) ^ (-((β.numComponents + β.numIsolatedComponents : ℕ) : ℝ) / 2) =
              (n : ℝ) ^ (-(m₀ : ℝ) / 2) * (n : ℝ)⁻¹ := by
            rw [hm_eq, Nat.cast_add, Nat.cast_ofNat]
            have hexp : (-((m₀ : ℝ) + 2) / 2) = (-(m₀ : ℝ) / 2) + (-1 : ℝ) := by ring
            rw [hexp, Real.rpow_add hpos, Real.rpow_neg_one]
          rw [hpow]
          exact heq n hn A hA
        exact ScalarDiagramEqInf.trans hstep (ih β₀.numVerts hnum β₀ rfl hβ₀_exp ι' hι'_E)

/-! ### Section 2: Two-Factor Scalar Intersection Patterns -/

/-- Two-element family `(a, t)` of scalar diagrams. -/
abbrev twoFamS (a t : ScalarDiagram) : Fin 2 → ScalarDiagram
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => t

theorem scalarDisjointUnionIncl_disjoint {k : ℕ} (b : Fin k → ScalarDiagram)
    {j₁ j₂ : Fin k} (hj : j₁ ≠ j₂)
    {u₁ : Fin (b j₁).numVerts} {u₂ : Fin (b j₂).numVerts} :
    scalarDisjointUnionIncl b j₁ u₁ ≠ scalarDisjointUnionIncl b j₂ u₂ := by
  intro h
  let eVert : (Σ j : Fin k, Fin (b j).numVerts) ≃ Fin (∑ j : Fin k, (b j).numVerts) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  have hsig : (⟨j₁, u₁⟩ : Σ j : Fin k, Fin (b j).numVerts) = ⟨j₂, u₂⟩ :=
    eVert.injective h
  exact hj (congrArg Sigma.fst hsig)

theorem disjointUnion_vertex_cases {k : ℕ} (b : Fin k → ScalarDiagram)
    (v : Fin (ScalarDiagram.disjointUnion b).numVerts) :
    ∃ (j : Fin k) (u : Fin (b j).numVerts), v = scalarDisjointUnionIncl b j u := by
  let eVert : (Σ j : Fin k, Fin (b j).numVerts) ≃ Fin (∑ j : Fin k, (b j).numVerts) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  exact ⟨(eVert.symm v).1, (eVert.symm v).2, (eVert.apply_symm_apply v).symm⟩

/-- The bottom intersection pattern `⊥` on `(a, disjointUnion b)` produces a scalar diagram
isomorphic to `disjointUnion (Fin.cons a b)`. -/
theorem disjointUnion_twoFamS_bot_iso (a : ScalarDiagram) {k : ℕ} (b : Fin k → ScalarDiagram) :
    Nonempty (ScalarDiagram.Iso
      ((ScalarDiagram.disjointUnion (twoFamS a (ScalarDiagram.disjointUnion b))).quotientBy ⊥)
      (ScalarDiagram.disjointUnion (Fin.cons a b))) := by
  classical
  let t := ScalarDiagram.disjointUnion b
  let f := twoFamS a t
  let G := ScalarDiagram.disjointUnion f
  let fb : Fin (k + 1) → ScalarDiagram := Fin.cons a b
  let H := ScalarDiagram.disjointUnion fb
  let Q := G.quotientBy ⊥
  let q := unrootedQuotientMap (m := G.numVerts) ⊥
  have hq_bij : Function.Bijective q :=
    ⟨fun u v h ↦ (unrootedQuotientMap_eq_iff ⊥ u v).mp h, unrootedQuotientMap_surjective ⊥⟩
  let eqG : Fin G.numVerts ≃ Fin Q.numVerts := Equiv.ofBijective q hq_bij
  let eB : (Σ j : Fin k, Fin (b j).numVerts) ≃ Fin t.numVerts :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma]; rfl)
  let eG : (Σ r : Fin 2, Fin (f r).numVerts) ≃ Fin G.numVerts :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_sigma, Fintype.card_fin]
      rfl)
  let eH : (Σ r : Fin (k + 1), Fin (fb r).numVerts) ≃ Fin H.numVerts :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma]; rfl)
  let eSig : (Σ r : Fin 2, Fin (f r).numVerts) ≃ (Σ r : Fin (k + 1), Fin (fb r).numVerts) :=
    { toFun := fun ⟨r, u⟩ ↦ match r, u with
        | ⟨0, _⟩, u => ⟨0, u⟩
        | ⟨1, _⟩, u => ⟨(eB.symm u).1.succ, (eB.symm u).2⟩
      invFun := fun ⟨r, u⟩ ↦
        Fin.cases (motive := fun r ↦ Fin (fb r).numVerts → Σ s : Fin 2, Fin (f s).numVerts)
          (fun u' ↦ ⟨0, u'⟩) (fun j u' ↦ ⟨1, eB ⟨j, u'⟩⟩) r u
      left_inv := fun ⟨r, u⟩ ↦ by
        rcases r with ⟨_ | _ | n, hn⟩
        · rfl
        · change (⟨1, eB ⟨(eB.symm u).1, (eB.symm u).2⟩⟩ : Σ s : Fin 2, Fin (f s).numVerts) = _
          simp
        · omega
      right_inv := fun ⟨r, u⟩ ↦ by
        cases r using Fin.cases with
        | zero => rfl
        | succ j =>
          change (⟨(eB.symm (eB ⟨j, u⟩)).1.succ, (eB.symm (eB ⟨j, u⟩)).2⟩ :
            Σ r : Fin (k + 1), Fin (fb r).numVerts) = _
          rw [eB.symm_apply_apply] }
  let eGH : Fin G.numVerts ≃ Fin H.numVerts := (eG.symm.trans eSig).trans eH
  let eTot : Fin Q.numVerts ≃ Fin H.numVerts := eqG.symm.trans eGH
  have hcomp0 : ∀ u : Fin a.numVerts,
      eGH (scalarDisjointUnionIncl f 0 u) = scalarDisjointUnionIncl (Fin.cons a b) 0 u := fun u ↦ by
    change eH (eSig (eG.symm (eG ⟨0, u⟩))) = eH ⟨0, u⟩
    rw [eG.symm_apply_apply]; rfl
  have hcomp1 : ∀ (j : Fin k) (u : Fin (b j).numVerts),
      eGH (scalarDisjointUnionIncl f 1 (scalarDisjointUnionIncl b j u)) =
        scalarDisjointUnionIncl (Fin.cons a b) j.succ u := fun j u ↦ by
    change eH (eSig (eG.symm (eG ⟨1, eB ⟨j, u⟩⟩))) = eH ⟨j.succ, u⟩
    rw [eG.symm_apply_apply]
    change eH ⟨(eB.symm (eB ⟨j, u⟩)).1.succ, (eB.symm (eB ⟨j, u⟩)).2⟩ = eH ⟨j.succ, u⟩
    rw [eB.symm_apply_apply]
  have hmap_M : ∀ (M_a : Multiset (Sym2 (Fin a.numVerts)))
      (M_b : ∀ j : Fin k, Multiset (Sym2 (Fin (b j).numVerts))),
      ((M_a.map (Sym2.map (scalarDisjointUnionIncl f 0)) +
        (∑ j : Fin k, (M_b j).map (Sym2.map (scalarDisjointUnionIncl b j))).map
          (Sym2.map (scalarDisjointUnionIncl f 1))).map
        (Sym2.map q)).map (Sym2.map eTot) =
      M_a.map (Sym2.map (scalarDisjointUnionIncl (Fin.cons a b) 0)) +
        ∑ j : Fin k, (M_b j).map (Sym2.map (scalarDisjointUnionIncl (Fin.cons a b) j.succ)) := by
    intro M_a M_b
    have hcomp_q : ∀ x, eTot (q x) = eGH x := fun x ↦ by
      have hq_inv : eqG.symm (q x) = x := eqG.symm_apply_apply x
      dsimp only [eTot]; rw [Equiv.trans_apply, hq_inv]
    rw [Multiset.map_map, Multiset.map_add, Multiset.map_map, Multiset.map_map,
      multiset_map_finset_sum]
    congr 1
    · refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, hcomp_q, hcomp0]; rfl
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, hcomp_q, hcomp1]; rfl
  refine ⟨{
    toEquiv := eTot
    map_edges1 := by
      have h1 : G.edges1 = a.edges1.map (Sym2.map (scalarDisjointUnionIncl f 0)) +
          t.edges1.map (Sym2.map (scalarDisjointUnionIncl f 1)) := Fin.sum_univ_two _
      have h2 : H.edges1 = a.edges1.map (Sym2.map (scalarDisjointUnionIncl (Fin.cons a b) 0)) +
          ∑ j : Fin k, (b j).edges1.map
            (Sym2.map (scalarDisjointUnionIncl (Fin.cons a b) j.succ)) := Fin.sum_univ_succ _
      change (G.edges1.map (Sym2.map q)).map (Sym2.map eTot) = H.edges1
      rw [h1, h2]
      exact hmap_M a.edges1 (fun j ↦ (b j).edges1)
    map_edges2 := by
      have h1 : G.edges2 = a.edges2.map (Sym2.map (scalarDisjointUnionIncl f 0)) +
          t.edges2.map (Sym2.map (scalarDisjointUnionIncl f 1)) := Fin.sum_univ_two _
      have h2 : H.edges2 = a.edges2.map (Sym2.map (scalarDisjointUnionIncl (Fin.cons a b) 0)) +
          ∑ j : Fin k, (b j).edges2.map
            (Sym2.map (scalarDisjointUnionIncl (Fin.cons a b) j.succ)) := Fin.sum_univ_succ _
      change (G.edges2.map (Sym2.map q)).map (Sym2.map eTot) = H.edges2
      rw [h1, h2]
      exact hmap_M a.edges2 (fun j ↦ (b j).edges2) }⟩

/-- Vertex-collapse map identifying `a` with component `j₀` of `disjointUnion b` via `φ`. -/
noncomputable def collapseMapS {k : ℕ} {a : ScalarDiagram} {b : Fin k → ScalarDiagram}
    (j₀ : Fin k) (φ : ScalarDiagram.Iso a (b j₀)) :
    Fin (ScalarDiagram.disjointUnion (twoFamS a (ScalarDiagram.disjointUnion b))).numVerts →
      Fin (ScalarDiagram.disjointUnion b).numVerts := by
  let t := ScalarDiagram.disjointUnion b
  let f := twoFamS a t
  let eG : (Σ r : Fin 2, Fin (f r).numVerts) ≃ Fin (ScalarDiagram.disjointUnion f).numVerts :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  exact fun v ↦ match eG.symm v with
    | ⟨⟨0, _⟩, u⟩ => scalarDisjointUnionIncl b j₀ (φ.toEquiv u)
    | ⟨⟨1, _⟩, u⟩ => u

theorem collapseMapS_incl0 {k : ℕ} {a : ScalarDiagram} {b : Fin k → ScalarDiagram}
    (j₀ : Fin k) (φ : ScalarDiagram.Iso a (b j₀)) (u : Fin a.numVerts) :
    collapseMapS j₀ φ (scalarDisjointUnionIncl (twoFamS a (ScalarDiagram.disjointUnion b)) 0 u) =
      scalarDisjointUnionIncl b j₀ (φ.toEquiv u) := by
  let t := ScalarDiagram.disjointUnion b
  let f := twoFamS a t
  let eG : (Σ r : Fin 2, Fin (f r).numVerts) ≃ Fin (ScalarDiagram.disjointUnion f).numVerts :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  change (match eG.symm (eG ⟨0, u⟩) with
    | ⟨⟨0, _⟩, x⟩ => scalarDisjointUnionIncl b j₀ (φ.toEquiv x)
    | ⟨⟨1, _⟩, x⟩ => x) = _
  rw [eG.symm_apply_apply]

theorem collapseMapS_incl1 {k : ℕ} {a : ScalarDiagram} {b : Fin k → ScalarDiagram}
    (j₀ : Fin k) (φ : ScalarDiagram.Iso a (b j₀)) (u : Fin (ScalarDiagram.disjointUnion b).numVerts)
      :
    collapseMapS j₀ φ (scalarDisjointUnionIncl (twoFamS a (ScalarDiagram.disjointUnion b)) 1 u) =
      u := by
  let t := ScalarDiagram.disjointUnion b
  let f := twoFamS a t
  let eG : (Σ r : Fin 2, Fin (f r).numVerts) ≃ Fin (ScalarDiagram.disjointUnion f).numVerts :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  change (match eG.symm (eG ⟨1, u⟩) with
    | ⟨⟨0, _⟩, x⟩ => scalarDisjointUnionIncl b j₀ (φ.toEquiv x)
    | ⟨⟨1, _⟩, x⟩ => x) = _
  rw [eG.symm_apply_apply]

/-- Scalar intersection pattern identifying `a` with component `j₀` of `disjointUnion b` via `φ`. -/
noncomputable def patOfIsoS {k : ℕ} {a : ScalarDiagram} {b : Fin k → ScalarDiagram}
    (j₀ : Fin k) (φ : ScalarDiagram.Iso a (b j₀)) :
    ScalarIntersectionPattern (twoFamS a (ScalarDiagram.disjointUnion b)) :=
  ⟨Setoid.ker (collapseMapS j₀ φ), fun r u v h ↦ by
    rcases r with ⟨_ | _ | m, hm⟩
    · have h' : collapseMapS j₀ φ
          (scalarDisjointUnionIncl (twoFamS a (ScalarDiagram.disjointUnion b)) 0 u) =
          collapseMapS j₀ φ
          (scalarDisjointUnionIncl (twoFamS a (ScalarDiagram.disjointUnion b)) 0 v) := h
      rw [collapseMapS_incl0, collapseMapS_incl0] at h'
      exact φ.toEquiv.injective ((scalarDisjointUnionIncl b j₀).injective h')
    · have h' : collapseMapS j₀ φ
          (scalarDisjointUnionIncl (twoFamS a (ScalarDiagram.disjointUnion b)) 1 u) =
          collapseMapS j₀ φ
          (scalarDisjointUnionIncl (twoFamS a (ScalarDiagram.disjointUnion b)) 1 v) := h
      rwa [collapseMapS_incl1, collapseMapS_incl1] at h'
    · omega⟩

theorem patOfIsoS_rel {k : ℕ} {a : ScalarDiagram} {b : Fin k → ScalarDiagram}
    (j₀ : Fin k) (φ : ScalarDiagram.Iso a (b j₀))
    (u v : Fin (ScalarDiagram.disjointUnion (twoFamS a (ScalarDiagram.disjointUnion b))).numVerts) :
    (patOfIsoS j₀ φ).1.r u v ↔ collapseMapS j₀ φ u = collapseMapS j₀ φ v := by
  rfl

theorem patOfIsoS_injective {k : ℕ} {a : ScalarDiagram} (ha : a.IsTree)
    {b : Fin k → ScalarDiagram} :
    Function.Injective (fun p : Σ j : Fin k, ScalarDiagram.Iso a (b j) ↦
      patOfIsoS p.1 p.2) := by
  rintro ⟨j₁, φ₁⟩ ⟨j₂, φ₂⟩ hEq
  have hrel : ∀ u v, collapseMapS j₁ φ₁ u = collapseMapS j₁ φ₁ v ↔
      collapseMapS j₂ φ₂ u = collapseMapS j₂ φ₂ v := fun u v ↦ by
    have h1 := congrArg (fun P : ScalarIntersectionPattern _ ↦ P.1.r u v) hEq
    exact iff_of_eq h1
  let f := twoFamS a (ScalarDiagram.disjointUnion b)
  have hmatch : ∀ u : Fin a.numVerts,
      scalarDisjointUnionIncl b j₁ (φ₁.toEquiv u) =
      scalarDisjointUnionIncl b j₂ (φ₂.toEquiv u) := fun u ↦ by
    have h1 : collapseMapS j₁ φ₁ (scalarDisjointUnionIncl f 0 u) =
        collapseMapS j₁ φ₁ (scalarDisjointUnionIncl f 1
          (scalarDisjointUnionIncl b j₁ (φ₁.toEquiv u))) := by
      dsimp only [f]; rw [collapseMapS_incl0, collapseMapS_incl1]
    have h2 := (hrel _ _).mp h1
    dsimp only [f] at h2
    rw [collapseMapS_incl0, collapseMapS_incl1] at h2
    exact h2.symm
  have u₀ : Fin a.numVerts := Classical.choice ha.2.connected.nonempty
  have hj : j₁ = j₂ := by
    by_contra hne
    exact scalarDisjointUnionIncl_disjoint b hne (hmatch u₀)
  subst hj
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext u
  exact congrArg Fin.val ((scalarDisjointUnionIncl b j₁).injective (hmatch u))

theorem patOfIsoS_ne_bot {k : ℕ} {a : ScalarDiagram} (ha : a.IsTree)
    {b : Fin k → ScalarDiagram} (j₀ : Fin k) (φ : ScalarDiagram.Iso a (b j₀)) :
    (patOfIsoS j₀ φ).1 ≠ ⊥ := by
  intro hbot
  let f := twoFamS a (ScalarDiagram.disjointUnion b)
  have u₀ : Fin a.numVerts := Classical.choice ha.2.connected.nonempty
  have hrel : (patOfIsoS j₀ φ).1.r
      (scalarDisjointUnionIncl f 0 u₀)
      (scalarDisjointUnionIncl f 1 (scalarDisjointUnionIncl b j₀ (φ.toEquiv u₀))) := by
    change collapseMapS j₀ φ _ = collapseMapS j₀ φ _
    dsimp only [f]; rw [collapseMapS_incl0, collapseMapS_incl1]
  rw [hbot] at hrel
  exact scalarDisjointUnionIncl_disjoint f (by decide : (0 : Fin 2) ≠ 1) hrel

lemma tree_edges1_card_add_one {a : ScalarDiagram} (ha : a.IsTree) :
    a.edges1.card + 1 = a.numVerts := by
  classical
  have hcard_e := ha.2.card_edgeFinset
  rw [Fintype.card_fin] at hcard_e
  have hfin : a.underlyingGraph.edgeFinset.card = a.edges1.card := by
    have hall : a.allEdges = a.edges1 := by simp [ScalarDiagram.allEdges_eq, ha.1.1]
    have hset : a.underlyingGraph.edgeFinset = a.edges1.toFinset := by
      ext e
      induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Multiset.mem_toFinset]
      constructor
      · intro hadj; have := hadj.2; rwa [hall] at this
      · intro hmem
        have hne : x ≠ y := fun h ↦ ha.1.2.2 _ hmem (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
        exact ⟨hne, by rwa [hall]⟩
    rw [hset, Multiset.toFinset_card_of_nodup ha.1.2.1]
  omega

/-- For `P = patOfIsoS j₀ φ`, the quotient scalar diagram `γ` has `combExponent = m + 2`,
`numComponents = m + 1`, `numIsolatedComponents = 1`, and reduces to the forest without `b j₀`. -/
theorem patOfIsoS_quotient_eqInf {m : ℕ} {a : ScalarDiagram} (ha : a.IsTree)
    {b : Fin (m + 1) → ScalarDiagram} (hb : ∀ j, (b j).IsTree)
    (j₀ : Fin (m + 1)) (φ : ScalarDiagram.Iso a (b j₀)) :
    let G := ScalarDiagram.disjointUnion (twoFamS a (ScalarDiagram.disjointUnion b))
    let γ := G.quotientBy (patOfIsoS j₀ φ).1
    γ.combExponent = (m + 2 : ℤ) ∧
      ScalarDiagramEqInf
        (fun n A ↦ (n : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2) * γ.evalScalar A)
        (fun n A ↦ (n : ℝ) ^ (-(m : ℝ) / 2) *
          (ScalarDiagram.disjointUnion (fun i : Fin m ↦ b (j₀.succAbove i))).evalScalar A) := by
  classical
  intro G γ
  let t := ScalarDiagram.disjointUnion b
  let f := twoFamS a t
  let q := unrootedQuotientMap (patOfIsoS j₀ φ).1
  have hq_eq_iff : ∀ u v, q u = q v ↔ collapseMapS j₀ φ u = collapseMapS j₀ φ v :=
    fun u v ↦ unrootedQuotientMap_eq_iff (patOfIsoS j₀ φ).1 u v
  let eQT : Fin t.numVerts ≃ Fin γ.numVerts :=
    Equiv.ofBijective (fun y ↦ q (scalarDisjointUnionIncl f 1 y))
      ⟨fun y₁ y₂ h ↦ by
        have := (hq_eq_iff _ _).mp h
        rwa [collapseMapS_incl1, collapseMapS_incl1] at this,
       fun z ↦ by
        obtain ⟨w, rfl⟩ := unrootedQuotientMap_surjective (patOfIsoS j₀ φ).1 z
        refine ⟨collapseMapS j₀ φ w, (hq_eq_iff _ _).mpr ?_⟩
        rw [collapseMapS_incl1]⟩
  have hq_eq : ∀ w, q w = eQT (collapseMapS j₀ φ w) := fun w ↦
    (hq_eq_iff _ _).mpr (by rw [collapseMapS_incl1])
  have hγE2 : γ.edges2 = 0 := by
    change G.edges2.map (Sym2.map q) = 0
    have hG2 : G.edges2 = a.edges2.map (Sym2.map (scalarDisjointUnionIncl f 0)) +
        t.edges2.map (Sym2.map (scalarDisjointUnionIncl f 1)) := Fin.sum_univ_two _
    have ht2 : t.edges2 = 0 := by
      change ∑ j : Fin (m + 1), (b j).edges2.map (Sym2.map (scalarDisjointUnionIncl b j)) = 0
      exact Finset.sum_eq_zero fun j _ ↦ by rw [(hb j).1.1, Multiset.map_zero]
    rw [hG2, ha.1.1, ht2, Multiset.map_zero, Multiset.map_zero, add_zero, Multiset.map_zero]
  let E_t : Multiset (Sym2 (Fin t.numVerts)) :=
    t.edges1 + (b j₀).edges1.map (Sym2.map (scalarDisjointUnionIncl b j₀))
  have hγE1 : γ.edges1 = E_t.map (Sym2.map eQT) := by
    change G.edges1.map (Sym2.map q) = _
    have hG1 : G.edges1 = a.edges1.map (Sym2.map (scalarDisjointUnionIncl f 0)) +
        t.edges1.map (Sym2.map (scalarDisjointUnionIncl f 1)) := Fin.sum_univ_two _
    dsimp only [E_t]
    rw [hG1, Multiset.map_add, Multiset.map_map, Multiset.map_map, Multiset.map_add]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, hq_eq]
      dsimp only [f]; rw [collapseMapS_incl1, collapseMapS_incl1]
    · rw [← φ.map_edges1, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, hq_eq]
      dsimp only [f]; rw [collapseMapS_incl0, collapseMapS_incl0]
  have ht_for : t.IsForest := disjointUnion_trees_isForest b hb
  have hE_γ_all : γ.allEdges = E_t.map (Sym2.map eQT) := by
    simp [ScalarDiagram.allEdges_eq, hγE1, hγE2]
  -- Underlying graph of `γ` is isomorphic to `t.underlyingGraph` via `eQT`!
  have hAdj_iff : ∀ x y : Fin t.numVerts,
      γ.underlyingGraph.Adj (eQT x) (eQT y) ↔ t.underlyingGraph.Adj x y := by
    intro x y
    have ht_all : t.allEdges = t.edges1 := by simp [ScalarDiagram.allEdges_eq, ht_for.1.1]
    simp only [ScalarDiagram.underlyingGraph_adj_eq, hE_γ_all, ht_all, eQT.injective.ne_iff]
    constructor
    · rintro ⟨hne, hmem⟩
      refine ⟨hne, ?_⟩
      have hmem' : s(x, y) ∈ E_t := by
        obtain ⟨e', he', hEq⟩ := Multiset.mem_map.mp hmem
        have : e' = s(x, y) := Sym2.map.injective eQT.injective hEq
        rwa [← this]
      rcases Multiset.mem_add.mp hmem' with h1 | h2
      · exact h1
      · change _ ∈ ∑ j : Fin (m + 1), (b j).edges1.map (Sym2.map (scalarDisjointUnionIncl b j))
        rw [← Multiset.count_pos, multiset_count_finset_sum]
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨j₀, Finset.mem_univ j₀, Multiset.count_pos.mpr h2⟩
    · rintro ⟨hne, hmem⟩
      refine ⟨hne, ?_⟩
      have hmk : s(eQT x, eQT y) = s(x, y).map eQT := rfl
      rw [hmk]
      exact Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inl hmem))
  -- Edge multiplicities in `E_t`
  have hcnt_b : ∀ (j : Fin (m + 1)) (e : Sym2 (Fin (b j).numVerts)),
      e ∈ (b j).edges1 →
      E_t.count (e.map (scalarDisjointUnionIncl b j)) = if j = j₀ then 2 else 1 := by
    intro j e he
    have ht_cnt : t.edges1.count (e.map (scalarDisjointUnionIncl b j)) = 1 := by
      have hmem : e.map (scalarDisjointUnionIncl b j) ∈ t.edges1 := by
        change _ ∈ ∑ r, (b r).edges1.map (Sym2.map (scalarDisjointUnionIncl b r))
        rw [← Multiset.count_pos, multiset_count_finset_sum]
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨j, Finset.mem_univ j, Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ he)⟩
      have hle := Multiset.nodup_iff_count_le_one.mp ht_for.1.2.1
        (e.map (scalarDisjointUnionIncl b j))
      have hpos := Multiset.count_pos.mpr hmem
      omega
    dsimp only [E_t]
    rw [Multiset.count_add, ht_cnt]
    by_cases hj : j = j₀
    · subst hj
      rw [ite_eq_left rfl, Multiset.count_map_eq_count' _ _
        (Sym2.map.injective (scalarDisjointUnionIncl b j).injective)]
      have hle := Multiset.nodup_iff_count_le_one.mp (hb j).1.2.1 e
      have hpos := Multiset.count_pos.mpr he
      omega
    · rw [ite_eq_right hj]
      have h0 : ((b j₀).edges1.map (Sym2.map (scalarDisjointUnionIncl b j₀))).count
          (e.map (scalarDisjointUnionIncl b j)) = 0 := by
        rw [Multiset.count_eq_zero]; intro hm
        obtain ⟨e₀, _, hEq⟩ := Multiset.mem_map.mp hm
        induction e using Sym2.ind with | _ x₁ y₁ =>
        induction e₀ using Sym2.ind with | _ x₂ y₂ =>
        rw [Sym2.map_mk, Sym2.map_mk] at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact scalarDisjointUnionIncl_disjoint b (Ne.symm hj) h1
        · exact scalarDisjointUnionIncl_disjoint b (Ne.symm hj) h1
      omega
  -- Isolated set of `γ` is precisely the image of `b j₀`!
  have hγ_iso : γ.isolatedSet =
      Finset.univ.image (fun u : Fin (b j₀).numVerts ↦ eQT (scalarDisjointUnionIncl b j₀ u)) := by
    ext z
    obtain ⟨y, rfl⟩ := eQT.surjective z
    simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro hall
      obtain ⟨j, u, rfl⟩ := disjointUnion_vertex_cases b y
      by_cases hj : j = j₀
      · subst hj; exact ⟨u, rfl⟩
      · exfalso
        obtain ⟨e, he, hue⟩ := (b j).no_isolated u
        have he1 : e ∈ (b j).edges1 := by
          rcases Multiset.mem_add.mp he with h1 | h2
          · exact h1
          · rw [(hb j).1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
        have hmem_Et : e.map (scalarDisjointUnionIncl b j) ∈ E_t := by
          dsimp only [E_t]
          refine Multiset.mem_add.mpr (Or.inl ?_)
          change _ ∈ ∑ r, (b r).edges1.map (Sym2.map (scalarDisjointUnionIncl b r))
          rw [← Multiset.count_pos, multiset_count_finset_sum]
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨j, Finset.mem_univ j, Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ he1)⟩
        have hmem_γ : (e.map (scalarDisjointUnionIncl b j)).map eQT ∈ γ.allEdges := by
          rw [hE_γ_all]; exact Multiset.mem_map_of_mem _ hmem_Et
        have hin : eQT (scalarDisjointUnionIncl b j u) ∈
            (e.map (scalarDisjointUnionIncl b j)).map eQT :=
          Sym2.mem_map.mpr ⟨scalarDisjointUnionIncl b j u, Sym2.mem_map.mpr ⟨u, hue, rfl⟩, rfl⟩
        rcases hall _ hmem_γ hin with hd | hc2
        · induction e using Sym2.ind with | _ x₁ x₂ =>
          simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
          have hxx := (scalarDisjointUnionIncl b j).injective (eQT.injective hd)
          exact (hb j).1.2.2 _ he1 (hxx ▸ Sym2.mk_isDiag_iff.mpr rfl)
        · rw [hE_γ_all, Multiset.count_map_eq_count' _ _ (Sym2.map.injective eQT.injective),
            hcnt_b j e he1, ite_eq_right hj] at hc2
          omega
    · rintro ⟨u, huEq⟩
      have hy : y = scalarDisjointUnionIncl b j₀ u := eQT.injective huEq.symm
      subst hy
      intro e he hmem
      rw [hE_γ_all] at he
      obtain ⟨e', he', rfl⟩ := Multiset.mem_map.mp he
      have hu_in : scalarDisjointUnionIncl b j₀ u ∈ e' := by
        obtain ⟨w, hw, hwEq⟩ := Sym2.mem_map.mp hmem
        rwa [← eQT.injective hwEq]
      have he'_in_bj0 : ∃ e₀ ∈ (b j₀).edges1, e' = e₀.map (scalarDisjointUnionIncl b j₀) := by
        rcases Multiset.mem_add.mp he' with h1 | h2
        · change e' ∈ ∑ r, (b r).edges1.map (Sym2.map (scalarDisjointUnionIncl b r)) at h1
          have hpos : 0 < (∑ r, (b r).edges1.map
              (Sym2.map (scalarDisjointUnionIncl b r))).count e' := Multiset.count_pos.mpr h1
          rw [multiset_count_finset_sum] at hpos
          obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
          obtain ⟨e₀, he₀, rfl⟩ :=
            Multiset.mem_map.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hj))
          obtain ⟨w, _, hwEq⟩ := Sym2.mem_map.mp hu_in
          have hjj : j = j₀ := by
            by_contra hne
            exact scalarDisjointUnionIncl_disjoint b hne hwEq
          subst hjj
          exact ⟨e₀, he₀, rfl⟩
        · obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp h2
          exact ⟨e₀, he₀, rfl⟩
      obtain ⟨e₀, he₀, rfl⟩ := he'_in_bj0
      refine Or.inr ?_
      rw [hE_γ_all, Multiset.count_map_eq_count' _ _ (Sym2.map.injective eQT.injective),
        hcnt_b j₀ e₀ he₀, ite_eq_left rfl]
  have hγ_iso_card : γ.isolatedSet.card = (b j₀).numVerts := by
    rw [hγ_iso, Finset.card_image_of_injective _ (fun u₁ u₂ h ↦
      (scalarDisjointUnionIncl b j₀).injective (eQT.injective h)), Finset.card_fin]
  have hγ_num : γ.numVerts = t.numVerts := by
    simpa [Fintype.card_fin] using (Fintype.card_congr eQT).symm
  have ht_e1_card : t.edges1.card + (m + 1) = t.numVerts := by
    have h1 : t.edges1.card = ∑ j : Fin (m + 1), (b j).edges1.card := by
      change (∑ j : Fin (m + 1), (b j).edges1.map (Sym2.map (scalarDisjointUnionIncl b j))).card = _
      rw [Multiset.card_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Multiset.card_map _ _
    have h2 : t.numVerts = ∑ j : Fin (m + 1), (b j).numVerts := rfl
    rw [h1, h2]
    have hsum : ∑ j : Fin (m + 1), ((b j).edges1.card + 1) = ∑ j : Fin (m + 1), (b j).numVerts :=
      Finset.sum_congr rfl fun j _ ↦ tree_edges1_card_add_one (hb j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hsum
    exact hsum
  have hγ_e1_card : γ.edges1.card = t.edges1.card + (b j₀).edges1.card := by
    rw [hγE1, Multiset.card_map, Multiset.card_add, Multiset.card_map]
  have hbj0_e : (b j₀).edges1.card + 1 = (b j₀).numVerts := tree_edges1_card_add_one (hb j₀)
  have hγ_exp : γ.combExponent = (m + 2 : ℤ) := by
    dsimp only [ScalarDiagram.combExponent_eq, ScalarDiagram.edgeWeight_eq]
    have hnum : (γ.numVerts : ℤ) = (t.numVerts : ℤ) := by exact_mod_cast hγ_num
    rw [hγ_e1_card, hγE2, Multiset.card_zero, hγ_iso_card]
    omega
  -- Compute `γ.numComponents = m + 1` and `γ.numIsolatedComponents = 1`!
  have hreach_iff : ∀ x y : Fin t.numVerts,
      γ.underlyingGraph.Reachable (eQT x) (eQT y) ↔ t.underlyingGraph.Reachable x y := by
    intro x y
    let eG : t.underlyingGraph ≃g γ.underlyingGraph :=
      { toEquiv := eQT
        map_rel_iff' := fun {a c} ↦ hAdj_iff a c }
    exact ⟨fun ⟨p⟩ ↦ ⟨p.map eG.symm.toHom |>.copy (eQT.symm_apply_apply x)
      (eQT.symm_apply_apply y)⟩, fun ⟨p⟩ ↦ ⟨p.map eG.toHom⟩⟩
  have ht_reach_iff : ∀ (j₁ j₂ : Fin (m + 1)) (u₁ : Fin (b j₁).numVerts) (u₂ : Fin (b j₂).numVerts),
      t.underlyingGraph.Reachable (scalarDisjointUnionIncl b j₁ u₁)
        (scalarDisjointUnionIncl b j₂ u₂) ↔ j₁ = j₂ := by
    intro j₁ j₂ u₁ u₂
    constructor
    · rintro ⟨p⟩
      have hsame : ∀ {v₁ v₂ : Fin t.numVerts}, t.underlyingGraph.Walk v₁ v₂ →
          ∀ {i₁ i₂ : Fin (m + 1)} {x₁ : Fin (b i₁).numVerts} {x₂ : Fin (b i₂).numVerts},
            v₁ = scalarDisjointUnionIncl b i₁ x₁ → v₂ = scalarDisjointUnionIncl b i₂ x₂ →
            i₁ = i₂ := by
        intro v₁ v₂ pw
        induction pw with
        | nil =>
          intro i₁ i₂ x₁ x₂ h1 h2
          by_contra hne
          exact scalarDisjointUnionIncl_disjoint b hne (h1.symm.trans h2)
        | @cons v₁ v₂ v₃ hadj rest ih =>
          intro i₁ i₂ x₁ x₂ h1 h2
          obtain ⟨i_mid, x_mid, hmid⟩ := disjointUnion_vertex_cases b v₂
          have hstep : i₁ = i_mid := by
            have he1 : s(v₁, v₂) ∈ t.edges1 := by
              rcases Multiset.mem_add.mp hadj.2 with h | h
              · exact h
              · rw [ht_for.1.1] at h; exact False.elim (Multiset.notMem_zero _ h)
            change s(v₁, v₂) ∈ ∑ r, (b r).edges1.map (Sym2.map (scalarDisjointUnionIncl b r)) at he1
            have hpos := Multiset.count_pos.mpr he1
            rw [multiset_count_finset_sum] at hpos
            obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
            obtain ⟨e₀, _, hEq⟩ :=
              Multiset.mem_map.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hr))
            have hv1 : v₁ ∈ e₀.map (scalarDisjointUnionIncl b r) := by
              rw [hEq]; exact Sym2.mem_mk_left _ _
            have hv2 : v₂ ∈ e₀.map (scalarDisjointUnionIncl b r) := by
              rw [hEq]; exact Sym2.mem_mk_right _ _
            obtain ⟨y₁, _, hy₁⟩ := Sym2.mem_map.mp hv1
            obtain ⟨y₂, _, hy₂⟩ := Sym2.mem_map.mp hv2
            have hr1 : r = i₁ := by
              by_contra hne; exact scalarDisjointUnionIncl_disjoint b hne (hy₁.trans h1)
            have hr2 : r = i_mid := by
              by_contra hne; exact scalarDisjointUnionIncl_disjoint b hne (hy₂.trans hmid)
            exact hr1.symm.trans hr2
          exact hstep.trans (ih hmid h2)
      exact hsame p rfl rfl
    · rintro rfl
      obtain ⟨p⟩ := (hb j₁).2.connected.preconnected u₁ u₂
      let homBj : (b j₁).underlyingGraph →g t.underlyingGraph :=
        ⟨scalarDisjointUnionIncl b j₁, fun {x y} hadj ↦ by
          refine ⟨fun h ↦ hadj.1 ((scalarDisjointUnionIncl b j₁).injective h), ?_⟩
          have he1 : s(x, y) ∈ (b j₁).edges1 := by
            rcases Multiset.mem_add.mp hadj.2 with h1 | h2
            · exact h1
            · rw [(hb j₁).1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
          refine Multiset.mem_add.mpr (Or.inl ?_)
          change s(scalarDisjointUnionIncl b j₁ x, scalarDisjointUnionIncl b j₁ y) ∈
            ∑ r, (b r).edges1.map (Sym2.map (scalarDisjointUnionIncl b r))
          rw [← Multiset.count_pos, multiset_count_finset_sum]
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨j₁, Finset.mem_univ j₁, Multiset.count_pos.mpr
              (Multiset.mem_map_of_mem _ he1)⟩⟩
      exact ⟨p.map homBj⟩
  have hcomp_eq : ∀ (j : Fin (m + 1)) (u : Fin (b j).numVerts),
      compOf γ.allEdges (eQT (scalarDisjointUnionIncl b j u)) =
        Finset.univ.image (fun x : Fin (b j).numVerts ↦ eQT (scalarDisjointUnionIncl b j x)) := by
    intro j u
    ext z
    obtain ⟨y, rfl⟩ := eQT.surjective z
    obtain ⟨j', x, rfl⟩ := disjointUnion_vertex_cases b y
    simp only [compOf_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    change γ.underlyingGraph.Reachable (eQT (scalarDisjointUnionIncl b j u))
      (eQT (scalarDisjointUnionIncl b j' x)) ↔ _
    rw [hreach_iff, ht_reach_iff]
    constructor
    · rintro rfl; exact ⟨x, rfl⟩
    · rintro ⟨w, hw⟩
      by_contra hne
      exact scalarDisjointUnionIncl_disjoint b hne (eQT.injective hw)
  let repVert (j : Fin (m + 1)) : Fin (b j).numVerts := Classical.choice (hb j).2.connected.nonempty
  have hcomps_img : componentsFinset γ.allEdges =
      Finset.univ.image (fun j : Fin (m + 1) ↦
        compOf γ.allEdges (eQT (scalarDisjointUnionIncl b j (repVert j)))) := by
    ext S
    simp only [componentsFinset_eq, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨y, rfl⟩ := eQT.surjective z
      obtain ⟨j, u, rfl⟩ := disjointUnion_vertex_cases b y
      refine ⟨j, ?_⟩
      rw [hcomp_eq j (repVert j), hcomp_eq j u]
    · rintro ⟨j, rfl⟩
      exact ⟨eQT (scalarDisjointUnionIncl b j (repVert j)), rfl⟩
  have hcomps_inj : Function.Injective (fun j : Fin (m + 1) ↦
      compOf γ.allEdges (eQT (scalarDisjointUnionIncl b j (repVert j)))) := by
    intro j₁ j₂ hEq
    dsimp only at hEq
    have hmem : eQT (scalarDisjointUnionIncl b j₁ (repVert j₁)) ∈
        compOf γ.allEdges (eQT (scalarDisjointUnionIncl b j₂ (repVert j₂))) := by
      rw [← hEq]; exact mem_compOf_self _ _
    rw [hcomp_eq j₂ (repVert j₂), Finset.mem_image] at hmem
    obtain ⟨w, _, hw⟩ := hmem
    by_contra hne
    exact scalarDisjointUnionIncl_disjoint b (Ne.symm hne) (eQT.injective hw)
  have hγ_c : γ.numComponents = m + 1 := by
    change (componentsFinset γ.allEdges).card = m + 1
    rw [hcomps_img, Finset.card_image_of_injective _ hcomps_inj, Finset.card_fin]
  have hγ_cI : γ.numIsolatedComponents = 1 := by
    change ((componentsFinset γ.allEdges).filter (fun S ↦ S ⊆ γ.isolatedSet)).card = 1
    have hfilt : (componentsFinset γ.allEdges).filter (fun S ↦ S ⊆ γ.isolatedSet) =
        {compOf γ.allEdges (eQT (scalarDisjointUnionIncl b j₀ (repVert j₀)))} := by
      ext S
      simp only [Finset.mem_filter, hcomps_img, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, rfl⟩, hsub⟩
        have hmem : eQT (scalarDisjointUnionIncl b j (repVert j)) ∈ γ.isolatedSet :=
          hsub (mem_compOf_self _ _)
        rw [hγ_iso, Finset.mem_image] at hmem
        obtain ⟨u, _, hu⟩ := hmem
        have hjj : j = j₀ := by
          by_contra hne
          exact scalarDisjointUnionIncl_disjoint b (Ne.symm hne) (eQT.injective hu)
        subst hjj; rfl
      · rintro rfl
        refine ⟨⟨j₀, rfl⟩, ?_⟩
        rw [hcomp_eq j₀ (repVert j₀), hγ_iso]
    rw [hfilt, Finset.card_singleton]
  refine ⟨hγ_exp, ?_⟩
  -- Build the embedding of `τ' := disjointUnion (fun i : Fin m ↦ b (j₀.succAbove i))` into `γ`!
  let b' : Fin m → ScalarDiagram := fun i ↦ b (j₀.succAbove i)
  let τ' := ScalarDiagram.disjointUnion b'
  have hτ'_for : τ'.IsForest := disjointUnion_trees_isForest b' (fun i ↦ hb (j₀.succAbove i))
  let eB : (Σ j : Fin (m + 1), Fin (b j).numVerts) ≃ Fin t.numVerts :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma]; rfl)
  let eB' : (Σ i : Fin m, Fin (b' i).numVerts) ≃ Fin τ'.numVerts :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma]; rfl)
  let ιT : Fin τ'.numVerts → Fin t.numVerts :=
    fun x ↦ eB ⟨j₀.succAbove (eB'.symm x).1, (eB'.symm x).2⟩
  have hιT_inj : Function.Injective ιT := by
    intro x₁ x₂ h
    have hsig := eB.injective h
    have hf : (eB'.symm x₁).1 = (eB'.symm x₂).1 :=
      j₀.succAbove_right_injective (congrArg Sigma.fst hsig)
    have hpair : eB'.symm x₁ = eB'.symm x₂ := Sigma.ext hf (Sigma.mk.inj hsig).2
    exact eB'.symm.injective hpair
  let ι : Fin τ'.numVerts ↪ Fin γ.numVerts :=
    ⟨eQT ∘ ιT, eQT.injective.comp hιT_inj⟩
  have hιT_incl : ∀ (i : Fin m) (u : Fin (b' i).numVerts),
      ιT (scalarDisjointUnionIncl b' i u) = scalarDisjointUnionIncl b (j₀.succAbove i) u := by
    intro i u
    change eB ⟨j₀.succAbove (eB'.symm (eB' ⟨i, u⟩)).1, (eB'.symm (eB' ⟨i, u⟩)).2⟩ =
      eB ⟨j₀.succAbove i, u⟩
    rw [eB'.symm_apply_apply]
  have hιE : multOneEdges γ.edges1 = τ'.edges1.map (Sym2.map ι) := by
    have hsplit_t : t.edges1 =
        (b j₀).edges1.map (Sym2.map (scalarDisjointUnionIncl b j₀)) +
        τ'.edges1.map (Sym2.map ιT) := by
      have hsum_eq := Fin.sum_univ_succAbove
        (fun j : Fin (m + 1) ↦ (b j).edges1.map (Sym2.map (scalarDisjointUnionIncl b j))) j₀
      change ∑ j : Fin (m + 1), (b j).edges1.map (Sym2.map (scalarDisjointUnionIncl b j)) = _
      rw [hsum_eq]
      congr 1
      change _ = (∑ i : Fin m, (b' i).edges1.map
        (Sym2.map (scalarDisjointUnionIncl b' i))).map (Sym2.map ιT)
      rw [multiset_map_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, hιT_incl]; rfl
    have hE_t_eq : E_t =
        τ'.edges1.map (Sym2.map ιT) +
        (b j₀).edges1.map (Sym2.map (scalarDisjointUnionIncl b j₀)) +
        (b j₀).edges1.map (Sym2.map (scalarDisjointUnionIncl b j₀)) := by
      dsimp only [E_t]; rw [hsplit_t]; abel
    have hmult1_Et : multOneEdges E_t = τ'.edges1.map (Sym2.map ιT) := by
      let A := τ'.edges1.map (Sym2.map ιT)
      let B := (b j₀).edges1.map (Sym2.map (scalarDisjointUnionIncl b j₀))
      have hnd_AB : (B + A).Nodup := hsplit_t ▸ ht_for.1.2.1
      rw [Multiset.nodup_add] at hnd_AB
      obtain ⟨_, hndA, hdisj⟩ := hnd_AB
      rw [Multiset.ext]; intro e
      simp only [multOneEdges_eq, Multiset.count_filter, hE_t_eq, Multiset.count_add]
      change (if A.count e + B.count e + B.count e = 1 then
        A.count e + B.count e + B.count e else 0) = A.count e
      by_cases heA : e ∈ A
      · have hnotB : e ∉ B := fun heB ↦ Multiset.disjoint_iff_ne.mp hdisj _ heB _ heA rfl
        have hcB : B.count e = 0 := Multiset.count_eq_zero.mpr hnotB
        have hcA1 : A.count e = 1 := by
          have hle := Multiset.nodup_iff_count_le_one.mp hndA e
          have hpos := Multiset.count_pos.mpr heA
          omega
        simp [hcA1, hcB]
      · have hcA0 : A.count e = 0 := Multiset.count_eq_zero.mpr heA
        rw [hcA0]; split_ifs with h
        · omega
        · rfl
    rw [hγE1, multOneEdges_map_injOn E_t eQT (fun _ _ _ _ h ↦ Sym2.map.injective eQT.injective h),
      hmult1_Et, Multiset.map_map]
    refine Multiset.map_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ x y => rfl
  have hτ'_c : τ'.numComponents = m := by
    let F : UnlabeledForest :=
      disjointUnionTreeFamily (fun i : Fin m ↦ ⟨ScalarFourierDiagram.mk (b' i),
        hb (j₀.succAbove i)⟩)
    have hF_c : F.1.numComponents = m := by
      let L : List UnlabeledTree :=
        List.ofFn (fun i : Fin m ↦ ⟨ScalarFourierDiagram.mk (b' i), hb (j₀.succAbove i)⟩)
      have hL_eq : disjointUnionTreeMultiset (L : Multiset UnlabeledTree) = F := by
        rw [disjointUnionTreeMultiset_coe]
        refine Subtype.ext ?_
        rw [disjointUnionTreeFamily_val, disjointUnionTreeFamily_val]
        refine Quotient.sound ?_
        let eI : Fin L.length ≃ Fin m := finCongr List.length_ofFn
        refine Nonempty.intro ?_
        let D₁ := ScalarDiagram.disjointUnion (fun i : Fin L.length ↦ Quotient.out (L.get i).1)
        let D₂ := ScalarDiagram.disjointUnion
          (fun i : Fin m ↦ Quotient.out (ScalarFourierDiagram.mk (b' i)))
        have hiso_i : ∀ i : Fin L.length,
            Nonempty (ScalarDiagram.Iso (Quotient.out (L.get i).1)
              (Quotient.out (ScalarFourierDiagram.mk (b' (eI i))))) := fun i ↦ by
          have hget : L.get i =
            ⟨ScalarFourierDiagram.mk (b' (eI i)), hb (j₀.succAbove (eI i))⟩ := by
            simp [L, eI]; rfl
          rw [hget]; exact ⟨ScalarDiagram.Iso.refl _⟩
        let f_i := fun i : Fin L.length ↦ Classical.choice (hiso_i i)
        let eV₁ : (Σ i : Fin L.length, Fin (Quotient.out (L.get i).1).numVerts) ≃ Fin D₁.numVerts :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma]; rfl)
        let eV₂ : (Σ j : Fin m, Fin (Quotient.out (ScalarFourierDiagram.mk (b' j))).numVerts) ≃
            Fin D₂.numVerts :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma]; rfl)
        let eS : (Σ i : Fin L.length, Fin (Quotient.out (L.get i).1).numVerts) ≃
            (Σ j : Fin m, Fin (Quotient.out (ScalarFourierDiagram.mk (b' j))).numVerts) :=
          Equiv.sigmaCongr eI (fun i ↦ (f_i i).toEquiv)
        let eTot : Fin D₁.numVerts ≃ Fin D₂.numVerts := (eV₁.symm.trans eS).trans eV₂
        refine {
          toEquiv := eTot
          map_edges1 := by
            change (∑ i : Fin L.length, (Quotient.out (L.get i).1).edges1.map
              (Sym2.map (scalarDisjointUnionIncl _ i))).map (Sym2.map eTot) =
              ∑ j : Fin m, (Quotient.out (ScalarFourierDiagram.mk (b' j))).edges1.map
                (Sym2.map (scalarDisjointUnionIncl _ j))
            rw [multiset_map_finset_sum]
            refine (Finset.sum_equiv eI (fun _ ↦ by simp) fun i _ ↦ ?_)
            rw [Multiset.map_map, ← (f_i i).map_edges1, Multiset.map_map]
            refine Multiset.map_congr rfl fun e _ ↦ ?_
            induction e using Sym2.ind with | _ x y =>
            simp only [Function.comp_apply, Sym2.map_mk]
            have hpt : ∀ z, eTot (scalarDisjointUnionIncl _ i z) =
                scalarDisjointUnionIncl _ (eI i) ((f_i i).toEquiv z) := fun z ↦ by
              change eV₂ (eS (eV₁.symm (eV₁ ⟨i, z⟩))) = eV₂ ⟨eI i, (f_i i).toEquiv z⟩
              rw [eV₁.symm_apply_apply]; rfl
            rw [hpt x, hpt y]
          map_edges2 := by
            change (∑ i : Fin L.length, (Quotient.out (L.get i).1).edges2.map
              (Sym2.map (scalarDisjointUnionIncl _ i))).map (Sym2.map eTot) =
              ∑ j : Fin m, (Quotient.out (ScalarFourierDiagram.mk (b' j))).edges2.map
                (Sym2.map (scalarDisjointUnionIncl _ j))
            rw [multiset_map_finset_sum]
            refine (Finset.sum_equiv eI (fun _ ↦ by simp) fun i _ ↦ ?_)
            rw [Multiset.map_map, ← (f_i i).map_edges2, Multiset.map_map]
            refine Multiset.map_congr rfl fun e _ ↦ ?_
            induction e using Sym2.ind with | _ x y =>
            simp only [Function.comp_apply, Sym2.map_mk]
            have hpt : ∀ z, eTot (scalarDisjointUnionIncl _ i z) =
                scalarDisjointUnionIncl _ (eI i) ((f_i i).toEquiv z) := fun z ↦ by
              change eV₂ (eS (eV₁.symm (eV₁ ⟨i, z⟩))) = eV₂ ⟨eI i, (f_i i).toEquiv z⟩
              rw [eV₁.symm_apply_apply]; rfl
            rw [hpt x, hpt y] }
      rw [← hL_eq, disjointUnionTreeMultiset_numComponents, Multiset.coe_card, List.length_ofFn]
    have hτ'_iso_F : Nonempty (ScalarDiagram.Iso τ'
        (ScalarDiagram.disjointUnion
          (fun i : Fin m ↦ Quotient.out (ScalarFourierDiagram.mk (b' i))))) := by
      have hiso_i : ∀ i : Fin m,
          Nonempty (ScalarDiagram.Iso (b' i) (Quotient.out (ScalarFourierDiagram.mk (b' i)))) :=
        fun i ↦ Quotient.exact (Quotient.out_eq (ScalarFourierDiagram.mk (b' i))).symm
      let f_i := fun i : Fin m ↦ Classical.choice (hiso_i i)
      let D₂ := ScalarDiagram.disjointUnion
        (fun i : Fin m ↦ Quotient.out (ScalarFourierDiagram.mk (b' i)))
      let eV₁ : (Σ i : Fin m, Fin (b' i).numVerts) ≃ Fin τ'.numVerts :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma]; rfl)
      let eV₂ : (Σ i : Fin m, Fin (Quotient.out (ScalarFourierDiagram.mk (b' i))).numVerts) ≃
          Fin D₂.numVerts :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma]; rfl)
      let eS := Equiv.sigmaCongrRight (fun i : Fin m ↦ (f_i i).toEquiv)
      let eTot : Fin τ'.numVerts ≃ Fin D₂.numVerts := (eV₁.symm.trans eS).trans eV₂
      refine ⟨{
        toEquiv := eTot
        map_edges1 := by
          change (∑ i : Fin m, (b' i).edges1.map
            (Sym2.map (scalarDisjointUnionIncl b' i))).map (Sym2.map eTot) = _
          rw [multiset_map_finset_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Multiset.map_map, ← (f_i i).map_edges1, Multiset.map_map]
          refine Multiset.map_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with | _ x y =>
          simp only [Function.comp_apply, Sym2.map_mk]
          have hpt : ∀ z, eTot (scalarDisjointUnionIncl b' i z) =
              scalarDisjointUnionIncl _ i ((f_i i).toEquiv z) := fun z ↦ by
            change eV₂ (eS (eV₁.symm (eV₁ ⟨i, z⟩))) = eV₂ ⟨i, (f_i i).toEquiv z⟩
            rw [eV₁.symm_apply_apply]; rfl
          rw [hpt x, hpt y]
        map_edges2 := by
          change (∑ i : Fin m, (b' i).edges2.map
            (Sym2.map (scalarDisjointUnionIncl b' i))).map (Sym2.map eTot) = _
          rw [multiset_map_finset_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Multiset.map_map, ← (f_i i).map_edges2, Multiset.map_map]
          refine Multiset.map_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with | _ x y =>
          simp only [Function.comp_apply, Sym2.map_mk]
          have hpt : ∀ z, eTot (scalarDisjointUnionIncl b' i z) =
              scalarDisjointUnionIncl _ i ((f_i i).toEquiv z) := fun z ↦ by
            change eV₂ (eS (eV₁.symm (eV₁ ⟨i, z⟩))) = eV₂ ⟨i, (f_i i).toEquiv z⟩
            rw [eV₁.symm_apply_apply]; rfl
          rw [hpt x, hpt y] }⟩
    have h1 := hτ'_iso_F.some.numComponents_eq
    rw [disjointUnionTreeFamily_val] at hF_c
    rw [h1]; exact hF_c
  have hmain := ScalarDiagram.eqInf_of_multOne_embedding γ τ'
    (by rw [hγ_c, hγ_cI]; omega) hτ'_for ι hιE
  rw [hγ_c, hγ_cI, hτ'_c] at hmain
  exact hmain


end Papers.arxiv_2404_07881

end
