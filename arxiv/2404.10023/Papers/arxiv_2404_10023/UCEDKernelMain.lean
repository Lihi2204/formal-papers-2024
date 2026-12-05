module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCEDKernel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Linear `≤ 6k` Vertex Kernel for `UCED` (`arXiv:2404.10023`, Theorem `\ref{kernel-UCED}`)
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem eed5_case2_correct_and_bound {G₁ : Graph} {d k₁ : ℕ}
    (hG₁ : IsCanonicalGraph G₁) (hfix : ucedAtFixpoint d G₁ k₁)
    (hn : 4 * k₁ + 1 ≤ G₁.vertices.length) (hd : d < 2 * k₁) :
    let reps := G₁.vertices.filter fun u =>
      decide (degreeNat G₁ u = d) && (neighborsList G₁ u).all fun v => decide (u < v)
    let xcnt := (2 * k₁) / (d + 1) + 1
    let keptReps := reps.take xcnt
    let keptVerts := G₁.vertices.filter fun v =>
      decide (degreeNat G₁ v ≠ d) ||
        keptReps.any fun r => decide (v = r) || G₁.adjBool r v
    let G₂ := inducedSubgraphList G₁ keptVerts
    G₂.distinctVertices.length ≤ 6 * k₁ ∧
    (HasUCEDSolution G₂.induced k₁ ↔ HasUCEDSolutionOfSize G₁.induced k₁ (d + 1)) := by
  classical
  intro reps xcnt keptReps keptVerts G₂
  have hdv₁ := isCanonicalGraph_distinctVertices hG₁
  have hVnd : G₁.vertices.Nodup := by rw [hG₁.1]; exact List.nodup_range
  have hKVnd : keptVerts.Nodup := hVnd.filter _
  -- Every degree-d vertex u has N[u] an isolated (d+1)-clique
  have hiso : ∀ u : {x // x ∈ G₁.vertices}, G₁.induced.degree u = d →
      ∀ v : {x // x ∈ G₁.vertices}, G₁.induced.Adj u v →
        G₁.induced.degree v = d ∧
          insert v (G₁.induced.neighborFinset v) = insert u (G₁.induced.neighborFinset u) := by
    intro u hdu v huv
    have hdv_le := hfix.2.2.2 u hdu v huv
    have hdv_ge := (hfix.1 v).1
    have hdv : G₁.induced.degree v = d := by omega
    refine ⟨hdv, ?_⟩
    have hclU := hfix.2.2.1 u hdu
    have hsub : insert u (G₁.induced.neighborFinset u) ⊆ insert v (G₁.induced.neighborFinset v)
      := by
      intro w hw
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hw ⊢
      by_cases hwv : w = v
      · exact Or.inl hwv
      · right
        rcases hw with rfl | huw
        · exact huv.symm
        · exact hclU
            (Set.mem_insert_of_mem u (Finset.mem_coe.mpr
              ((SimpleGraph.mem_neighborFinset G₁.induced u v).mpr huv)))
            (Set.mem_insert_of_mem u (Finset.mem_coe.mpr
              ((SimpleGraph.mem_neighborFinset G₁.induced u w).mpr huw)))
            (Ne.symm hwv)
    have hcard : (insert u (G₁.induced.neighborFinset u)).card =
        (insert v (G₁.induced.neighborFinset v)).card := by
      rw [Finset.card_insert_of_notMem (G₁.induced.notMem_neighborFinset_self u),
        Finset.card_insert_of_notMem (G₁.induced.notMem_neighborFinset_self v),
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
        hdu, hdv]
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm
  -- Vertex count bound ≤ 6 * k₁
  have hbound : G₂.distinctVertices.length ≤ 6 * k₁ := by
    have hG2len : G₂.distinctVertices.length = keptVerts.length := by
      rw [← List.toFinset_card_of_nodup (Graph.nodup_distinctVertices G₂),
        ← List.toFinset_card_of_nodup hKVnd]
      congr 1; ext x; simp [Graph.mem_distinctVertices, G₂, inducedSubgraphList_def]
    rw [hG2len]
    let Snon := G₁.vertices.filter fun v => decide (degreeNat G₁ v ≠ d)
    let Sdeg := G₁.vertices.filter fun v =>
      keptReps.any fun r => decide (v = r) || G₁.adjBool r v
    have hsubU : keptVerts.toFinset ⊆ Snon.toFinset ∪ Sdeg.toFinset := by
      intro v hv
      simp only [keptVerts, Snon, Sdeg, List.mem_toFinset, Finset.mem_union, List.mem_filter,
        Bool.or_eq_true] at hv ⊢
      rcases hv with ⟨hvV, h1 | h2⟩
      · exact Or.inl ⟨hvV, h1⟩
      · exact Or.inr ⟨hvV, h2⟩
    have hSnon : Snon.toFinset.card ≤ 2 * k₁ := by
      rw [List.toFinset_card_of_nodup (hVnd.filter _)]
      have hcnt : Snon.length = nonDegCount G₁ d := by
        simp_rw [nonDegCount_def]; rw [hdv₁]
      rw [hcnt, nonDegCount_eq_card_filter]
      exact hfix.2.1
    have hSdeg : Sdeg.toFinset.card ≤ keptReps.length * (d + 1) := by
      have hsubB : Sdeg.toFinset ⊆ keptReps.toFinset.biUnion fun r =>
          (r :: neighborsList G₁ r).toFinset := by
        intro v hv
        simp only [Sdeg, List.mem_toFinset, List.mem_filter, List.any_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hv
        obtain ⟨hvV, r, hr, hvr⟩ := hv
        rw [Finset.mem_biUnion]
        refine ⟨r, List.mem_toFinset.mpr hr, ?_⟩
        rw [List.mem_toFinset, List.mem_cons]
        rcases hvr with rfl | hrv
        · exact Or.inl rfl
        · exact Or.inr ((mem_neighborsList G₁ r v).mpr ⟨hvV, hrv⟩)
      have hcardB : ∀ r ∈ keptReps.toFinset, (r :: neighborsList G₁ r).toFinset.card ≤ d + 1 := by
        intro r hr
        have hr' : r ∈ reps := List.mem_of_mem_take (List.mem_toFinset.mp hr)
        have hdr : degreeNat G₁ r = d := by
          simp only [reps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hr'
          exact hr'.2.1
        exact (List.toFinset_card_le _).trans (by
          simp only [List.length_cons]; simp_rw [degreeNat_def] at hdr; omega)
      calc
        Sdeg.toFinset.card ≤ (keptReps.toFinset.biUnion fun r =>
            (r :: neighborsList G₁ r).toFinset).card := Finset.card_le_card hsubB
        _ ≤ ∑ r ∈ keptReps.toFinset, (r :: neighborsList G₁ r).toFinset.card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ keptReps.toFinset, (d + 1) := Finset.sum_le_sum hcardB
        _ = keptReps.toFinset.card * (d + 1) := by simp
        _ ≤ keptReps.length * (d + 1) := Nat.mul_le_mul_right _ (List.toFinset_card_le _)
    have hKRepLen : keptReps.length ≤ xcnt := List.length_take_le xcnt reps
    have hxcnt_mul : xcnt * (d + 1) ≤ 4 * k₁ := by
      have hdiv : (2 * k₁) / (d + 1) * (d + 1) ≤ 2 * k₁ := Nat.div_mul_le_self (2 * k₁) (d + 1)
      have hmul : xcnt * (d + 1) = (2 * k₁) / (d + 1) * (d + 1) + (d + 1) := by
        simp [xcnt, Nat.add_mul]
      omega
    have htot : keptVerts.length ≤ Snon.toFinset.card + Sdeg.toFinset.card := by
      rw [← List.toFinset_card_of_nodup hKVnd]
      exact (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
    have hmul2 : keptReps.length * (d + 1) ≤ xcnt * (d + 1) :=
      Nat.mul_le_mul_right (d + 1) hKRepLen
    omega
  refine ⟨hbound, ?_⟩
  -- Equivalence proof:
  -- Every vertex in G₁ \ keptVerts has degree d and no edges to keptVerts
  have hKV_sub_V : ∀ v ∈ keptVerts, v ∈ G₁.vertices := fun v hv => List.mem_of_mem_filter hv
  have hcomp_closed : ∀ u v : ℕ, u ∈ G₁.vertices → v ∈ G₁.vertices → G₁.toSimpleGraph.Adj u v →
      (u ∈ keptVerts ↔ v ∈ keptVerts) := by
    intro u v hu hv huv
    have hside : ∀ a b : ℕ, a ∈ G₁.vertices → b ∈ G₁.vertices → G₁.toSimpleGraph.Adj a b →
        a ∈ keptVerts → b ∈ keptVerts := by
      intro a b ha hb hab haK
      simp only [keptVerts, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        Graph.adjBool_eq_true_iff] at haK ⊢
      refine ⟨hb, ?_⟩
      by_cases hdb : degreeNat G₁ b = d
      · right
        have hdb' : G₁.induced.degree ⟨b, hb⟩ = d := by
          rw [← degreeNat_eq_degree G₁ ⟨b, hb⟩]; exact hdb
        have ⟨hda', hNbeq⟩ := hiso ⟨b, hb⟩ hdb' ⟨a, ha⟩ hab.symm
        have hda : degreeNat G₁ a = d := by rw [degreeNat_eq_degree G₁ ⟨a, ha⟩]; exact hda'
        rcases haK.2 with hne | ⟨r, hr, har⟩
        · exact absurd hda hne
        · refine ⟨r, hr, ?_⟩
          have hrV : r ∈ G₁.vertices := List.mem_of_mem_filter (List.mem_of_mem_take hr)
          have hrMem : (⟨r, hrV⟩ : {x // x ∈ G₁.vertices}) ∈
              insert ⟨a, ha⟩ (G₁.induced.neighborFinset ⟨a, ha⟩) := by
            simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, Subtype.mk.injEq]
            rcases har with rfl | hra
            · exact Or.inl rfl
            · exact Or.inr hra.symm
          rw [hNbeq] at hrMem
          simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, Subtype.mk.injEq] at hrMem
          rcases hrMem with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
      · exact Or.inl hdb
    exact ⟨hside u v hu hv huv, hside v u hv hu huv.symm⟩
  -- Degrees of vertices in G₂ equal their degrees in G₁!
  have hdegG2 : ∀ v : {x // x ∈ G₂.vertices},
      G₂.induced.degree v = G₁.induced.degree ⟨v.1, hKV_sub_V v.1 v.2⟩ := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => ⟨u.1, hKV_sub_V u.1 u.2⟩) ?_ ?_ ?_
    · intro u hu
      simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj] at hu ⊢
      exact (inducedSubgraphList_adj_iff G₁ keptVerts v.2 u.2).mp hu
    · intro _ _ _ _ h; exact Subtype.ext (Subtype.mk.inj h)
    · intro u hu
      simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj] at hu
      have huK : u.1 ∈ keptVerts :=
        (hcomp_closed v.1 u.1 (hKV_sub_V v.1 v.2) u.2 hu).mp v.2
      refine ⟨⟨u.1, huK⟩, ?_, Subtype.ext rfl⟩
      simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
      exact (inducedSubgraphList_adj_iff G₁ keptVerts v.2 huK).mpr hu
  -- Every vertex of degree d in G₁ is in N[r] for a unique r ∈ reps
  have hex_rep : ∀ v ∈ G₁.vertices, degreeNat G₁ v = d →
      ∃ r ∈ reps, v = r ∨ G₁.toSimpleGraph.Adj r v := by
    intro v hv hdv
    have hdv' : G₁.induced.degree ⟨v, hv⟩ = d := by rw [← degreeNat_eq_degree G₁ ⟨v, hv⟩]; exact hdv
    let Cfin : Finset ℕ := (insert ⟨v, hv⟩ (G₁.induced.neighborFinset ⟨v, hv⟩)).image Subtype.val
    have hCne : Cfin.Nonempty :=
      ⟨v, Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_insert_self _ _, rfl⟩⟩
    let r := Cfin.min' hCne
    have hrMem : r ∈ Cfin := Finset.min'_mem Cfin hCne
    obtain ⟨⟨r', hrV⟩, hrIn, hrEq⟩ := Finset.mem_image.mp hrMem
    dsimp only at hrEq
    have hr_adj : r' = v ∨ G₁.induced.Adj ⟨v, hv⟩ ⟨r', hrV⟩ := by
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, Subtype.mk.injEq] at hrIn
      exact hrIn
    have ⟨hdr', hNbEq⟩ : G₁.induced.degree ⟨r', hrV⟩ = d ∧
        insert ⟨r', hrV⟩ (G₁.induced.neighborFinset ⟨r', hrV⟩) =
          insert ⟨v, hv⟩ (G₁.induced.neighborFinset ⟨v, hv⟩) := by
      rcases hr_adj with rfl | hvr
      · exact ⟨hdv', rfl⟩
      · exact hiso ⟨v, hv⟩ hdv' ⟨r', hrV⟩ hvr
    have hrRep : r' ∈ reps := by
      simp only [reps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨hrV, by rw [degreeNat_eq_degree G₁ ⟨r', hrV⟩]; exact hdr', ?_⟩
      intro w hw
      have hwV := ((mem_neighborsList G₁ r' w).mp hw).1
      have hrw := ((mem_neighborsList G₁ r' w).mp hw).2
      have hwInC : w ∈ Cfin := by
        refine Finset.mem_image.mpr ⟨⟨w, hwV⟩, ?_, rfl⟩
        rw [← hNbEq]
        exact Finset.mem_insert_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact hrw)
      have hle : r' ≤ w := by rw [hrEq]; exact Finset.min'_le Cfin w hwInC
      have hne : r' ≠ w := G₁.toSimpleGraph.ne_of_adj hrw
      omega
    refine ⟨r', hrRep, ?_⟩
    rcases hr_adj with rfl | hvr
    · exact Or.inl rfl
    · exact Or.inr hvr.symm
  -- G₂ has at least 2 * k₁ + 1 vertices of degree d!
  have hmajG2 : 2 * k₁ + 1 ≤
      (Finset.univ.filter fun v : {x // x ∈ G₂.vertices} => G₂.induced.degree v = d).card := by
    by_cases hle : reps.length ≤ xcnt
    · have htake : keptReps = reps := List.take_of_length_le hle
      have hKVeq : keptVerts = G₁.vertices := by
        refine List.filter_eq_self.mpr fun v hv => ?_
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Graph.adjBool_eq_true_iff]
        by_cases hdv : degreeNat G₁ v = d
        · right; rw [htake]; exact hex_rep v hv hdv
        · left; exact hdv
      have hcardEq :
          (Finset.univ.filter fun v : {x // x ∈ G₂.vertices} => G₂.induced.degree v = d).card =
          (Finset.univ.filter fun v : {x // x ∈ G₁.vertices} => G₁.induced.degree v = d).card := by
        refine Finset.card_bij (fun v _ => ⟨v.1, hKV_sub_V v.1 v.2⟩) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rw [← hdegG2 v]; exact hv
        · intro _ _ _ _ h; exact Subtype.ext (Subtype.mk.inj h)
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hv2 : v.1 ∈ G₂.vertices := by change v.1 ∈ keptVerts; rw [hKVeq]; exact v.2
          refine ⟨⟨v.1, hv2⟩, ?_, Subtype.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hdegG2 ⟨v.1, hv2⟩]; exact hv
      rw [hcardEq]
      have htotV : Fintype.card {x // x ∈ G₁.vertices} = G₁.vertices.length := by
        rw [Fintype.card_congr G₁.vertexEquiv.symm, Fintype.card_fin, hdv₁]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset {x // x ∈ G₁.vertices})) (p := fun v => G₁.induced.degree v = d)
      have hne := hfix.2.1
      simp only [Finset.card_univ, htotV] at hpart
      simp only [ne_eq] at hne
      omega
    · have hkrLen : keptReps.length = xcnt := List.length_take_of_le (Nat.le_of_not_ge hle)
      have hkrNd : keptReps.Nodup := (hVnd.filter _).take
      have hdisj : ∀ r₁ ∈ keptReps.toFinset, ∀ r₂ ∈ keptReps.toFinset, r₁ ≠ r₂ →
          Disjoint (r₁ :: neighborsList G₁ r₁).toFinset (r₂ :: neighborsList G₁ r₂).toFinset := by
        intro r₁ hr₁ r₂ hr₂ hne
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have hr₁' : r₁ ∈ reps := List.mem_of_mem_take (List.mem_toFinset.mp hr₁)
        have hr₂' : r₂ ∈ reps := List.mem_of_mem_take (List.mem_toFinset.mp hr₂)
        simp only [reps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true] at hr₁' hr₂'
        rw [List.mem_toFinset, List.mem_cons] at hw₁ hw₂
        have hwV : w ∈ G₁.vertices := by
          rcases hw₁ with rfl | h
          · exact hr₁'.1
          · exact ((mem_neighborsList G₁ r₁ w).mp h).1
        have hEq1 : insert ⟨w, hwV⟩ (G₁.induced.neighborFinset ⟨w, hwV⟩) =
            insert ⟨r₁, hr₁'.1⟩ (G₁.induced.neighborFinset ⟨r₁, hr₁'.1⟩) := by
          rcases hw₁ with rfl | h
          · rfl
          · exact (hiso ⟨r₁, hr₁'.1⟩ (by rw [← degreeNat_eq_degree G₁ ⟨r₁, hr₁'.1⟩]; exact hr₁'.2.1)
              ⟨w, hwV⟩ ((mem_neighborsList G₁ r₁ w).mp h).2).2
        have hEq2 : insert ⟨w, hwV⟩ (G₁.induced.neighborFinset ⟨w, hwV⟩) =
            insert ⟨r₂, hr₂'.1⟩ (G₁.induced.neighborFinset ⟨r₂, hr₂'.1⟩) := by
          rcases hw₂ with rfl | h
          · rfl
          · exact (hiso ⟨r₂, hr₂'.1⟩ (by rw [← degreeNat_eq_degree G₁ ⟨r₂, hr₂'.1⟩]; exact hr₂'.2.1)
              ⟨w, hwV⟩ ((mem_neighborsList G₁ r₂ w).mp h).2).2
        have h12 : (⟨r₂, hr₂'.1⟩ : {x // x ∈ G₁.vertices}) ∈
            insert ⟨r₁, hr₁'.1⟩ (G₁.induced.neighborFinset ⟨r₁, hr₁'.1⟩) := by
          rw [← hEq1, hEq2]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, Subtype.mk.injEq] at h12
        rcases h12 with h | hadj
        · exact hne h.symm
        · have hlt1 : r₁ < r₂ := hr₁'.2.2 r₂ ((mem_neighborsList G₁ r₁ r₂).mpr ⟨hr₂'.1, hadj⟩)
          have hlt2 : r₂ < r₁ := hr₂'.2.2 r₁ ((mem_neighborsList G₁ r₂ r₁).mpr ⟨hr₁'.1, hadj.symm⟩)
          omega
      let U : Finset ℕ := keptReps.toFinset.biUnion fun r => (r :: neighborsList G₁ r).toFinset
      have hUcard : U.card = xcnt * (d + 1) := by
        rw [Finset.card_biUnion hdisj]
        have hterm : ∀ r ∈ keptReps.toFinset, (r :: neighborsList G₁ r).toFinset.card = d + 1 := by
          intro r hr
          have hr' : r ∈ reps := List.mem_of_mem_take (List.mem_toFinset.mp hr)
          simp only [reps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hr'
          have hndR : (r :: neighborsList G₁ r).Nodup := by
            refine List.nodup_cons.mpr ⟨?_, nodup_neighborsList G₁ r⟩
            intro hrr
            exact G₁.toSimpleGraph.loopless.irrefl r ((mem_neighborsList G₁ r r).mp hrr).2
          rw [List.toFinset_card_of_nodup hndR, List.length_cons]
          have := hr'.2.1; simp_rw [degreeNat_def] at this; omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
          List.toFinset_card_of_nodup hkrNd, hkrLen]
      have hUinG2 : ∀ v ∈ U, ∃ hv2 : v ∈ G₂.vertices, G₂.induced.degree ⟨v, hv2⟩ = d := by
        intro v hvU
        obtain ⟨r, hr, hvR⟩ := Finset.mem_biUnion.mp hvU
        have hr' : r ∈ reps := List.mem_of_mem_take (List.mem_toFinset.mp hr)
        simp only [reps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hr'
        rw [List.mem_toFinset, List.mem_cons] at hvR
        have hvV : v ∈ G₁.vertices := by
          rcases hvR with rfl | h
          · exact hr'.1
          · exact ((mem_neighborsList G₁ r v).mp h).1
        have hv2 : v ∈ G₂.vertices := by
          change v ∈ keptVerts
          simp only [keptVerts, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
            decide_eq_true_eq, Graph.adjBool_eq_true_iff]
          refine ⟨hvV, Or.inr ⟨r, List.mem_toFinset.mp hr, ?_⟩⟩
          rcases hvR with rfl | h
          · exact Or.inl rfl
          · exact Or.inr ((mem_neighborsList G₁ r v).mp h).2
        refine ⟨hv2, ?_⟩
        rw [hdegG2 ⟨v, hv2⟩]
        rcases hvR with rfl | h
        · rw [← degreeNat_eq_degree G₁ ⟨v, hr'.1⟩]; exact hr'.2.1
        · exact (hiso ⟨r, hr'.1⟩ (by rw [← degreeNat_eq_degree G₁ ⟨r, hr'.1⟩]; exact hr'.2.1)
            ⟨v, hvV⟩ ((mem_neighborsList G₁ r v).mp h).2).1
      have hUpos : 0 < U.card := by
        rw [hUcard]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos d)
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hUpos
      have hUle : U.card ≤
          (Finset.univ.filter fun v : {x // x ∈ G₂.vertices} => G₂.induced.degree v = d).card := by
        refine Finset.card_le_card_of_injOn
          (fun v => if h : v ∈ U then ⟨v, (hUinG2 v h).1⟩ else ⟨u₀, (hUinG2 u₀ hu₀).1⟩) ?_ ?_
        · intro v hv
          have hv' : v ∈ U := hv
          dsimp only
          rw [dite_eq_left hv']
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hUinG2 v hv').2
        · intro v₁ hv₁ v₂ hv₂ heq
          have hv₁' : v₁ ∈ U := hv₁
          have hv₂' : v₂ ∈ U := hv₂
          dsimp only at heq
          rw [dite_eq_left hv₁', dite_eq_left hv₂'] at heq
          exact Subtype.mk.inj heq
      have hgt : 2 * k₁ + 1 ≤ xcnt * (d + 1) := by
        have hlt := Nat.lt_div_mul_add (a := 2 * k₁) (b := d + 1) (Nat.succ_pos d)
        have hmul : xcnt * (d + 1) = (2 * k₁) / (d + 1) * (d + 1) + (d + 1) := by
          simp [xcnt, Nat.add_mul]
        omega
      omega
  -- Now prove HasUCEDSolution G₂.induced k₁ ↔ HasUCEDSolutionOfSize G₁.induced k₁ (d + 1)
  constructor
  · intro hsol2
    obtain ⟨F₂, hF₂sub, hF₂card, hU₂⟩ := uced_size_forced hmajG2 hsol2
    let liftV : {x // x ∈ G₂.vertices} → {x // x ∈ G₁.vertices} :=
      fun x => ⟨x.1, hKV_sub_V x.1 x.2⟩
    have hliftInj : Function.Injective liftV := fun a b h => Subtype.ext (Subtype.mk.inj h)
    let F₁ : Finset (Sym2 {x // x ∈ G₁.vertices}) := F₂.image (Sym2.map liftV)
    refine ⟨F₁, ?_, (Finset.card_image_le).trans hF₂card, ?_⟩
    · intro e he
      simp only [Finset.mem_coe, F₁, Finset.mem_image] at he
      obtain ⟨e₂, he₂, rfl⟩ := he
      induction e₂ using Sym2.ind with
      | _ a b =>
        have hab : G₂.induced.Adj a b := hF₂sub he₂
        exact (inducedSubgraphList_adj_iff G₁ keptVerts a.2 b.2).mp hab
    · rw [isUniformClusterGraphOfSize_iff_cluster_and_deg] at hU₂ ⊢
      have hadj_del : ∀ a b : {x // x ∈ G₁.vertices},
          (G₁.induced.deleteEdges (F₁ : Set _)).Adj a b ↔
            (∃ ha : a.1 ∈ keptVerts, ∃ hb : b.1 ∈ keptVerts,
              (G₂.induced.deleteEdges (F₂ : Set _)).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
            (a.1 ∉ keptVerts ∧ b.1 ∉ keptVerts ∧ G₁.induced.Adj a b) := by
        intro a b
        simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, F₁, Finset.mem_image]
        constructor
        · rintro ⟨hab, hnotF⟩
          by_cases ha : a.1 ∈ keptVerts
          · have hb : b.1 ∈ keptVerts := (hcomp_closed a.1 b.1 a.2 b.2 hab).mp ha
            left
            refine ⟨ha, hb, (inducedSubgraphList_adj_iff G₁ keptVerts ha hb).mpr hab, ?_⟩
            intro hmem
            exact hnotF ⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩), hmem, rfl⟩
          · have hb : b.1 ∉ keptVerts := fun hb' => ha ((hcomp_closed a.1 b.1 a.2 b.2 hab).mpr hb')
            exact Or.inr ⟨ha, hb, hab⟩
        · rintro (⟨ha, hb, hab2, hnot2⟩ | ⟨ha, hb, hab⟩)
          · refine ⟨(inducedSubgraphList_adj_iff G₁ keptVerts ha hb).mp hab2, ?_⟩
            rintro ⟨e₂, he₂, heq⟩
            have heq' : e₂ = s(⟨a.1, ha⟩, ⟨b.1, hb⟩) :=
              Sym2.map.injective hliftInj heq
            subst heq'; exact hnot2 he₂
          · refine ⟨hab, ?_⟩
            rintro ⟨e₂, _, heq⟩
            induction e₂ using Sym2.ind with
            | _ x y =>
              change s(liftV x, liftV y) = s(a, b) at heq
              simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                Prod.swap_prod_mk] at heq
              rcases heq with ⟨hx, _⟩ | ⟨_, hx⟩
              · exact ha (hx ▸ x.2)
              · exact ha (hx ▸ y.2)
      refine ⟨?_, ?_⟩
      · rw [isClusterGraph_iff_adj_trans]
        intro u v w huw huv hvw
        rw [hadj_del] at huv hvw ⊢
        rcases huv with ⟨hu, hv, huv2⟩ | ⟨hu, hv, huv1⟩
        · rcases hvw with ⟨_, hw, hvw2⟩ | ⟨hv', _, _⟩
          · exact Or.inl ⟨hu, hw, isClusterGraph_iff_adj_trans.mp hU₂.1 ⟨u.1, hu⟩ ⟨v.1, hv⟩
              ⟨w.1, hw⟩ (fun h => huw (Subtype.ext (Subtype.mk.inj h))) huv2 hvw2⟩
          · exact absurd hv hv'
        · rcases hvw with ⟨hv', _, _⟩ | ⟨_, hw, hvw1⟩
          · exact absurd hv' hv
          · have hdv : G₁.induced.degree v = d := by
              by_contra hne
              apply hv
              simp only [keptVerts, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
              exact ⟨v.2, Or.inl (by rw [degreeNat_eq_degree G₁ v]; exact hne)⟩
            have hclV := hfix.2.2.1 v hdv
            exact Or.inr ⟨hu, hw, hclV
              (Set.mem_insert_of_mem v (Finset.mem_coe.mpr
                ((SimpleGraph.mem_neighborFinset G₁.induced v u).mpr huv1.symm)))
              (Set.mem_insert_of_mem v (Finset.mem_coe.mpr
                ((SimpleGraph.mem_neighborFinset G₁.induced v w).mpr hvw1)))
              huw⟩
      · intro v
        by_cases hv : v.1 ∈ keptVerts
        · have hdegEq : (G₁.induced.deleteEdges (F₁ : Set _)).degree v =
              (G₂.induced.deleteEdges (F₂ : Set _)).degree ⟨v.1, hv⟩ := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij
              (fun u hu =>
                have huK : u.1 ∈ keptVerts := by
                  simp only [SimpleGraph.mem_neighborFinset, hadj_del] at hu
                  rcases hu with ⟨_, hb, _⟩ | ⟨hv', _, _⟩
                  · exact hb
                  · exact absurd hv hv'
                ⟨u.1, huK⟩) ?_ ?_ ?_
            · intro u hu
              simp only [SimpleGraph.mem_neighborFinset, hadj_del] at hu ⊢
              rcases hu with ⟨_, hb, huv2⟩ | ⟨hv', _, _⟩
              · exact huv2
              · exact absurd hv hv'
            · intro _ _ _ _ h; exact Subtype.ext (Subtype.mk.inj h)
            · intro u hu
              simp only [SimpleGraph.mem_neighborFinset] at hu
              refine ⟨⟨u.1, hKV_sub_V u.1 u.2⟩, ?_, Subtype.ext rfl⟩
              simp only [SimpleGraph.mem_neighborFinset, hadj_del]
              exact Or.inl ⟨hv, u.2, hu⟩
          rw [hdegEq]; exact hU₂.2 ⟨v.1, hv⟩
        · have hdv : G₁.induced.degree v = d := by
            by_contra hne
            apply hv
            simp only [keptVerts, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨v.2, Or.inl (by rw [degreeNat_eq_degree G₁ v]; exact hne)⟩
          have hdegEq : (G₁.induced.deleteEdges (F₁ : Set _)).degree v = G₁.induced.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1; ext u
            simp only [SimpleGraph.mem_neighborFinset, hadj_del]
            constructor
            · rintro (⟨hv', _, _⟩ | ⟨_, _, huv⟩)
              · exact absurd hv' hv
              · exact huv
            · intro huv
              have hu : u.1 ∉ keptVerts :=
                fun hu' => hv ((hcomp_closed v.1 u.1 v.2 u.2 huv).mpr hu')
              exact Or.inr ⟨hv, hu, huv⟩
          rw [hdegEq, hdv]
  · rintro ⟨F₁, hF₁sub, hF₁card, hU₁⟩
    rw [isUniformClusterGraphOfSize_iff_cluster_and_deg] at hU₁
    -- Every edge of F₁ must have both endpoints in keptVerts (otherwise some vertex outside
    -- keptVerts, which has degree d, loses an edge and drops below degree d!)
    have hF₁inKV : ∀ e ∈ F₁, ∀ v : {x // x ∈ G₁.vertices}, v ∈ e → v.1 ∈ keptVerts := by
      intro e he v hve
      by_contra hvNot
      have hdv : G₁.induced.degree v = d := by
        by_contra hne
        apply hvNot
        simp only [keptVerts, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨v.2, Or.inl (by rw [degreeNat_eq_degree G₁ v]; exact hne)⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G₁.induced.Adj a b := hF₁sub he
        have hlt : (G₁.induced.deleteEdges (F₁ : Set _)).degree v < G₁.induced.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro w hw
            simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw ⊢
            exact hw.1
          · intro heq
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · have hbMem : b ∈ (G₁.induced.deleteEdges (F₁ : Set _)).neighborFinset v := by
                rw [heq, SimpleGraph.mem_neighborFinset]; exact hab
              rw [SimpleGraph.mem_neighborFinset] at hbMem
              exact (SimpleGraph.deleteEdges_adj.mp hbMem).2 he
            · have haMem : a ∈ (G₁.induced.deleteEdges (F₁ : Set _)).neighborFinset v := by
                rw [heq, SimpleGraph.mem_neighborFinset]; exact hab.symm
              rw [SimpleGraph.mem_neighborFinset] at haMem
              have hba : s(v, a) ∈ F₁ := by rwa [Sym2.eq_swap]
              exact (SimpleGraph.deleteEdges_adj.mp haMem).2 hba
        have hdv' := hU₁.2 v
        omega
    let liftV : {x // x ∈ G₂.vertices} → {x // x ∈ G₁.vertices} :=
      fun x => ⟨x.1, hKV_sub_V x.1 x.2⟩
    have hliftInj : Function.Injective liftV := fun a b h =>
      Subtype.ext (Subtype.mk.inj h)
    let F₂ : Finset (Sym2 {x // x ∈ G₂.vertices}) :=
      G₂.induced.edgeFinset.filter fun e => Sym2.map liftV e ∈ F₁
    refine ⟨F₂, ?_, ?_, d + 1, ?_⟩
    · intro e he
      simp only [Finset.mem_coe, F₂, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      exact he.1
    · have hle : F₂.card ≤ F₁.card := by
        refine Finset.card_le_card_of_injOn (Sym2.map liftV) ?_ ?_
        · intro e he
          simp only [Finset.mem_coe, F₂, Finset.mem_filter] at he; exact he.2
        · intro _ _ _ _ h
          exact Sym2.map.injective hliftInj h
      exact hle.trans hF₁card
    · rw [isUniformClusterGraphOfSize_iff_cluster_and_deg]
      have hadj2 : ∀ a b : {x // x ∈ G₂.vertices},
          (G₂.induced.deleteEdges (F₂ : Set _)).Adj a b ↔
            (G₁.induced.deleteEdges (F₁ : Set _)).Adj (liftV a) (liftV b) := by
        intro a b
        simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, F₂, Finset.mem_filter,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        have hmap : Sym2.map liftV s(a, b) = s(liftV a, liftV b) := rfl
        rw [hmap]
        constructor
        · rintro ⟨hab, hnot⟩
          exact ⟨(inducedSubgraphList_adj_iff G₁ keptVerts a.2 b.2).mp hab,
            fun hF => hnot ⟨hab, hF⟩⟩
        · rintro ⟨hab, hnot⟩
          exact ⟨(inducedSubgraphList_adj_iff G₁ keptVerts a.2 b.2).mpr hab,
            fun h => hnot h.2⟩
      refine ⟨?_, ?_⟩
      · rw [isClusterGraph_iff_adj_trans]
        intro u v w huw huv hvw
        rw [hadj2] at huv hvw ⊢
        exact isClusterGraph_iff_adj_trans.mp hU₁.1 (liftV u) (liftV v) (liftV w)
          (fun h => huw (hliftInj h)) huv hvw
      · intro v
        have hdegEq : (G₂.induced.deleteEdges (F₂ : Set _)).degree v =
            (G₁.induced.deleteEdges (F₁ : Set _)).degree (liftV v) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun u _ => liftV u) ?_ ?_ ?_
          · intro u hu
            simp only [SimpleGraph.mem_neighborFinset] at hu ⊢
            exact (hadj2 v u).mp hu
          · intro _ _ _ _ h; exact hliftInj h
          · intro u hu
            simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hu
            have huK : u.1 ∈ keptVerts := (hcomp_closed v.1 u.1 (hKV_sub_V v.1 v.2) u.2 hu.1).mp v.2
            refine ⟨⟨u.1, huK⟩, ?_, Subtype.ext rfl⟩
            simp only [SimpleGraph.mem_neighborFinset]
            exact (hadj2 v ⟨u.1, huK⟩).mpr (SimpleGraph.deleteEdges_adj.mpr hu)
        rw [hdegEq]; exact hU₁.2 (liftV v)

/-- Correctness, parameter bound, and `≤ 6k` vertex bound of `ucedKernelRaw`. -/
theorem ucedKernelRaw_spec (x : Graph × ℕ) :
    (ucedKernelRaw x ∈ UCED ↔ x ∈ UCED) ∧
    (ucedKernelRaw x).2 ≤ x.2 ∧
    (1 ≤ x.2 → (ucedKernelRaw x).1.distinctVertices.length ≤ 6 * x.2) ∧
    (ucedKernelRaw x).1.distinctVertices.length ≤ 6 * x.2 + 3 := by
  classical
  rcases x with ⟨G, k⟩
  set G₀ := normalizeGraph G
  have hG₀ : IsCanonicalGraph G₀ := isCanonicalGraph_normalizeGraph G
  have hdv₀ := isCanonicalGraph_distinctVertices hG₀
  have hiso0 : (G₀, k) ∈ UCED ↔ (G, k) ∈ UCED :=
    UCED_iso_invariant G₀ G k ⟨normalizeGraphIso G⟩
  rw [ucedKernelRaw_def]
  dsimp only
  by_cases hk0 : k = 0
  · subst hk0
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hU : isUniformClusterBool G₀ = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hU)]
      have hU' : IsUniformClusterGraph G₀.induced := (isUniformClusterBool_eq_true_iff G₀).mp hU
      have hmem0 : (G₀, 0) ∈ UCED := ⟨∅, by simp, by simp, by simpa using hU'⟩
      have hK0 : (graphK0, 0) ∈ UCED :=
        ⟨∅, by simp, by simp, by simpa using graphK0_isUniformClusterGraph⟩
      refine ⟨by rw [← hiso0]; exact ⟨fun _ => hmem0, fun _ => hK0⟩, le_rfl,
        fun h => by omega, by decide⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hU)]
      have hU' : ¬ IsUniformClusterGraph G₀.induced := fun h =>
        hU ((isUniformClusterBool_eq_true_iff G₀).mpr h)
      have hnot0 : (G₀, 0) ∉ UCED := by
        rintro ⟨F, _, hFc, hUg⟩
        obtain rfl : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hFc)
        exact hU' (by simpa using hUg)
      have hP3 : (graphP3, 0) ∉ UCED := graphP3_notMem_zero_all_problems.2.2.2.2.1
      refine ⟨by rw [← hiso0]; exact ⟨fun h => absurd h hP3, fun h => absurd h hnot0⟩, le_rfl,
        fun h => by omega, by decide⟩
  · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hbeqF : (k == 0) = false := beq_false_of_ne hk0
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hbeqF]; decide))]
    by_cases hnle : G₀.vertices.length ≤ 4 * k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hnle))]
      refine ⟨hiso0, le_rfl, fun _ => by rw [hdv₀]; omega, by rw [hdv₀]; omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [decide_eq_false hnle]; decide))]
      have hn : 4 * k + 1 ≤ G₀.vertices.length := by omega
      cases hmv : findMajorityVertex G₀ k with
      | none =>
        dsimp only
        have hno : (G₀, k) ∉ UCED := by
          intro hsol
          obtain ⟨F, hsub, hcard, c, hU⟩ := hsol
          have hmaj : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
              G₀.induced.degree v ≠ c - 1).card ≤ 2 * k := by
            have hsubT : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
                G₀.induced.degree v ≠ c - 1) ⊆ touchedVertices F := by
              intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              by_contra hnt
              have hd := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 v
              rw [degree_deleteEdges_eq_of_notMem_touched G₀.induced F hnt] at hd
              exact hv (by omega)
            exact (Finset.card_le_card hsubT).trans ((card_touchedVertices_le F).trans (by omega))
          have hcardV : Fintype.card {x // x ∈ G₀.vertices} = G₀.vertices.length := by
            rw [Fintype.card_congr G₀.vertexEquiv.symm, Fintype.card_fin, hdv₀]
          have hpart := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset {x // x ∈ G₀.vertices}))
            (p := fun v => G₀.induced.degree v = c - 1)
          simp only [Finset.card_univ, hcardV] at hpart
          have hmaj' : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
              ¬G₀.induced.degree v = c - 1).card ≤ 2 * k := hmaj
          have hpos : 0 < (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
              G₀.induced.degree v = c - 1).card := by omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hnone := List.find?_eq_none.mp hmv v.1 (Graph.mem_distinctVertices.mpr v.2)
          apply hnone
          rw [decide_eq_true_eq, nonDegCount_eq_card_filter, degreeNat_eq_degree G₀ v, hv]
          exact hmaj
        have hP3 : (graphP3, 0) ∉ UCED := graphP3_notMem_zero_all_problems.2.2.2.2.1
        refine ⟨by rw [← hiso0]; exact ⟨fun h => absurd h hP3, fun h => absurd h hno⟩,
          Nat.zero_le k,
          fun _ => by
            have : graphP3.distinctVertices.length = 3 := by decide
            omega,
          by
            have : graphP3.distinctVertices.length = 3 := by decide
            omega⟩
      | some v₀ =>
        dsimp only
        set d := degreeNat G₀ v₀
        have hv₀_pred := List.find?_some hmv
        rw [decide_eq_true_eq, nonDegCount_eq_card_filter] at hv₀_pred
        have hv₀_pred' : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
            ¬G₀.induced.degree v = d).card ≤ 2 * k := hv₀_pred
        have hcardV : Fintype.card {x // x ∈ G₀.vertices} = G₀.vertices.length := by
          rw [Fintype.card_congr G₀.vertexEquiv.symm, Fintype.card_fin, hdv₀]
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset {x // x ∈ G₀.vertices}))
          (p := fun v => G₀.induced.degree v = d)
        simp only [Finset.card_univ, hcardV] at hpart
        have hmaj₀ : 2 * k + 1 ≤
            (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
              G₀.induced.degree v = d).card := by omega
        have hforced₀ : (G₀, k) ∈ UCED ↔ HasUCEDSolutionOfSize G₀.induced k (d + 1) :=
          ⟨uced_size_forced hmaj₀, fun h => hasUCEDSolution_iff_exists_size.mpr ⟨d + 1, h⟩⟩
        have hiter := uced_iter_spec d hG₀ k
        set st := (ucedStep d)^[G₀.vertices.length + 1] (G₀, k, true)
        set G₁ := st.1
        set k₁ := st.2.1
        set ok := st.2.2
        rcases hiter with ⟨hG₁, hv₁, hk₁, hiff₁, hfix₁⟩
        by_cases hok : ok = false
        · simp only [hok, Bool.not_false, ↓reduceIte]
          have hno : (G₀, k) ∉ UCED := by
            intro h
            have h1 := (hiff₁.mp (hforced₀.mp h)).1
            change st.2.2 = false at hok
            rw [hok] at h1; cases h1
          have hP3 : (graphP3, 0) ∉ UCED := graphP3_notMem_zero_all_problems.2.2.2.2.1
          refine ⟨by rw [← hiso0]; exact ⟨fun h => absurd h hP3, fun h => absurd h hno⟩,
            Nat.zero_le k, fun _ => by
              have : graphP3.distinctVertices.length = 3 := by decide
              omega,
            by
              have : graphP3.distinctVertices.length = 3 := by decide
              omega⟩
        · have hokT : ok = true := Bool.eq_true_of_not_eq_false hok
          simp only [hokT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hfix := hfix₁ hokT
          by_cases hd1 : 2 * k₁ ≤ d
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hd1))]
            have hU₁ : IsUniformClusterGraphOfSize G₁.induced (d + 1) :=
              uced_case1_uniform hd1 (fun v => (hfix.1 v).1) hfix.2.1 hfix.2.2.1 hfix.2.2.2
            have hsol₁ : HasUCEDSolutionOfSize G₁.induced k₁ (d + 1) :=
              ⟨∅, by simp, Nat.zero_le _, by simpa using hU₁⟩
            have hyes₀ : (G₀, k) ∈ UCED := hforced₀.mpr (hiff₁.mpr ⟨hokT, hsol₁⟩)
            have hK2 : (graphK2, 0) ∈ UCED := (graphK2_mem_all_problems 0).2.2.2.2.1
            refine ⟨by rw [← hiso0]; exact ⟨fun _ => hyes₀, fun _ => hK2⟩,
              Nat.zero_le k, fun _ => by
                dsimp only
                have : graphK2.distinctVertices.length = 2 := by decide
                omega,
              by
                dsimp only
                have : graphK2.distinctVertices.length = 2 := by decide
                omega⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hd1]))]
            have hdlt : d < 2 * k₁ := Nat.lt_of_not_ge hd1
            have hn₁ : 4 * k₁ + 1 ≤ G₁.vertices.length := by rw [hv₁]; omega
            have hcase2 := eed5_case2_correct_and_bound hG₁ hfix hn₁ hdlt
            refine ⟨?_, hk₁, fun _ => hcase2.1.trans (by omega), hcase2.1.trans (by omega)⟩
            rw [← hiso0, hforced₀, hiff₁]
            change st.2.2 = true at hokT
            simp only [hokT, true_and]
            exact hcase2.2

private def ucedStepSome (q : (ℕ × (Graph × ℕ × Bool)) × ℕ) : Graph × ℕ × Bool :=
  let G := q.1.2.1
  let k' := q.1.2.2.1
  let C := q.2 :: neighborsList G q.2
  let edges' := G.edges.filter fun e =>
    (C.contains e.1 && C.contains e.2) || (!C.contains e.1 && !C.contains e.2)
  let w := G.edges.length - edges'.length
  if decide (k' < w) then (G, k', false)
  else (⟨G.vertices, edges'⟩, k' - w, true)

private theorem computableInPolyTime_ucedStepSome :
    ComputableInPolyTime ucedStepSome
      (encPair (encPair encUnary (encPair encGraph (encPair encNat encBool))) encNat)
      (encPair encGraph (encPair encNat encBool)) := by
  let encSt := encPair encGraph (encPair encNat encBool)
  let encIn := encPair encUnary encSt
  let encQ := encPair encIn encNat
  have hGv : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hGe : ComputableInPolyTime Graph.edges encGraph (encList (encPair encNat encNat)) := by
    fun_prop
  have hGq := ((fst encGraph (encPair encNat encBool)).comp (snd encUnary encSt)).comp
    (fst encIn encNat)
  have hkq := ((fst encNat encBool).comp
    ((snd encGraph (encPair encNat encBool)).comp (snd encUnary encSt))).comp (fst encIn encNat)
  have hVq := hGv.comp hGq
  have hedges := hGe.comp hGq
  have hC := ComputableInPolyTime.cons' (snd encIn encNat)
    (computableInPolyTime_neighborsList.comp (hGq.prod (snd encIn encNat)))
  have hedges' : ComputableInPolyTime
      (fun q : (ℕ × (Graph × ℕ × Bool)) × ℕ =>
        let C := q.2 :: neighborsList q.1.2.1 q.2
        q.1.2.1.edges.filter fun e =>
          (C.contains e.1 && C.contains e.2) || (!C.contains e.1 && !C.contains e.2))
      encQ (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hedges ?_
    have hCq := hC.comp (fst encQ (encPair encNat encNat))
    have he1 := (fst encNat encNat).comp (snd encQ (encPair encNat encNat))
    have he2 := (snd encNat encNat).comp (snd encQ (encPair encNat encNat))
    have hmem : ComputableInPolyTime (fun r : List ℕ × ℕ => r.1.contains r.2)
        (encPair (encList encNat) encNat) encBool := by polytime
    have h1 := hmem.comp (hCq.prod he1)
    have h2 := hmem.comp (hCq.prod he2)
    refine (bool_or.comp ((bool_and.comp (h1.prod h2)).prod
      (bool_and.comp ((bool_not.comp h1).prod (bool_not.comp h2))))).of_enc_eq fun _ => ?_
    apply congrArg encBool; dsimp only [Function.comp_apply]
  have hlenE := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encPair encNat encNat)).comp hedges)
  have hlenE' := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encPair encNat encNat)).comp hedges')
  have hw := ComputableInPolyTime.binary_sub' hlenE hlenE'
  have hcond := ComputableInPolyTime.binary_lt' hkq hw
  have hG' := encGraph_mk_polyTime hVq hedges'
  have hk' := ComputableInPolyTime.binary_sub' hkq hw
  have hfalse : ComputableInPolyTime (fun _ : (ℕ × (Graph × ℕ × Bool)) × ℕ => false)
      encQ encBool := const false
  have htrue : ComputableInPolyTime (fun _ : (ℕ × (Graph × ℕ × Bool)) × ℕ => true)
      encQ encBool := const true
  refine (hcond.ite (hGq.prod (hkq.prod hfalse)) (hG'.prod (hk'.prod htrue))).of_enc_eq fun q => ?_
  apply congrArg encSt
  dsimp only [Function.comp_apply, ucedStepSome]

/-- Polynomial-time computability of `ucedStep`. -/
theorem computableInPolyTime_ucedStep :
    ComputableInPolyTime (fun p : ℕ × (Graph × ℕ × Bool) => ucedStep p.1 p.2)
      (encPair encUnary (encPair encGraph (encPair encNat encBool)))
      (encPair encGraph (encPair encNat encBool)) := by
  let encSt := encPair encGraph (encPair encNat encBool)
  let encIn := encPair encUnary encSt
  have hGv : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hd : ComputableInPolyTime (fun p : ℕ × (Graph × ℕ × Bool) => p.1) encIn encUnary :=
    fst encUnary encSt
  have hG : ComputableInPolyTime (fun p : ℕ × (Graph × ℕ × Bool) => p.2.1) encIn encGraph :=
    (fst encGraph (encPair encNat encBool)).comp (snd encUnary encSt)
  have hk : ComputableInPolyTime (fun p : ℕ × (Graph × ℕ × Bool) => p.2.2.1) encIn encNat :=
    (fst encNat encBool).comp ((snd encGraph (encPair encNat encBool)).comp (snd encUnary encSt))
  have hok : ComputableInPolyTime (fun p : ℕ × (Graph × ℕ × Bool) => p.2.2.2) encIn encBool :=
    (snd encNat encBool).comp ((snd encGraph (encPair encNat encBool)).comp (snd encUnary encSt))
  have hfalse : ComputableInPolyTime (fun _ : ℕ × (Graph × ℕ × Bool) => false) encIn encBool :=
    const false
  have htrue : ComputableInPolyTime (fun _ : ℕ × (Graph × ℕ × Bool) => true) encIn encBool :=
    const true
  have hfail : ComputableInPolyTime (fun p : ℕ × (Graph × ℕ × Bool) => (p.2.1, p.2.2.1, false))
      encIn encSt := hG.prod (hk.prod hfalse)
  have hkeep : ComputableInPolyTime (fun p : ℕ × (Graph × ℕ × Bool) => (p.2.1, p.2.2.1, true))
      encIn encSt := hG.prod (hk.prod htrue)
  have hV := hGv.comp hG
  -- Condition 1: EED1
  have hc1 : ComputableInPolyTime
      (fun p : ℕ × (Graph × ℕ × Bool) =>
        p.2.1.vertices.any fun v =>
          decide (degreeNat p.2.1 v < p.1) || decide (p.1 + p.2.2.1 < degreeNat p.2.1 v))
      encIn encBool := by
    refine ComputableInPolyTime.anyWithInput hV ?_
    have hdv_b := ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_degreeNat.comp ((hG.comp (fst encIn encNat)).prod (snd encIn encNat)))
    have hd_b := ComputableInPolyTime.unary_to_binary.comp (hd.comp (fst encIn encNat))
    have hdk_b := ComputableInPolyTime.binary_add' hd_b (hk.comp (fst encIn encNat))
    have hlt1 := ComputableInPolyTime.binary_lt' hdv_b hd_b
    have hlt2 := ComputableInPolyTime.binary_lt' hdk_b hdv_b
    exact (bool_or.comp (hlt1.prod hlt2)).of_enc_eq fun _ => by
      apply congrArg encBool; dsimp only [Function.comp_apply]
  -- Condition 2: EED2
  have hc2 : ComputableInPolyTime
      (fun p : ℕ × (Graph × ℕ × Bool) => decide (2 * p.2.2.1 < nonDegCount p.2.1 p.1))
      encIn encBool := by
    have h2k : ComputableInPolyTime (fun p : ℕ × (Graph × ℕ × Bool) => 2 * p.2.2.1)
        encIn encNat :=
      (ComputableInPolyTime.binary_add' hk hk).of_enc_eq fun p => by congr 1; omega
    have hnd := ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_nonDegCount.comp (hG.prod hd))
    exact ComputableInPolyTime.binary_lt' h2k hnd
  -- Condition 3: EED3
  have hc3 : ComputableInPolyTime
      (fun p : ℕ × (Graph × ℕ × Bool) =>
        p.2.1.vertices.any fun u =>
          decide (degreeNat p.2.1 u = p.1) &&
            !isCliqueList p.2.1 (u :: neighborsList p.2.1 u))
      encIn encBool := by
    refine ComputableInPolyTime.anyWithInput hV ?_
    have hdu := computableInPolyTime_degreeNat.comp
      ((hG.comp (fst encIn encNat)).prod (snd encIn encNat))
    have heq : ComputableInPolyTime
        (fun q : (ℕ × (Graph × ℕ × Bool)) × ℕ => decide (degreeNat q.1.2.1 q.2 = q.1.1))
        (encPair encIn encNat) encBool :=
      (ComputableInPolyTime.unary_beq hdu (hd.comp (fst encIn encNat))).of_enc_eq fun q => by
        apply congrArg encBool; rw [Bool.eq_iff_iff]; simp
    have hC := ComputableInPolyTime.cons' (snd encIn encNat)
      (computableInPolyTime_neighborsList.comp
        ((hG.comp (fst encIn encNat)).prod (snd encIn encNat)))
    have hcl := computableInPolyTime_isCliqueList.comp ((hG.comp (fst encIn encNat)).prod hC)
    exact (bool_and.comp (heq.prod (bool_not.comp hcl))).of_enc_eq fun _ => by
      apply congrArg encBool; dsimp only [Function.comp_apply]
  -- Condition 4: EED4 find?
  have hfind : ComputableInPolyTime
      (fun p : ℕ × (Graph × ℕ × Bool) =>
        p.2.1.vertices.find? fun u =>
          decide (degreeNat p.2.1 u = p.1) &&
            (neighborsList p.2.1 u).any fun v => decide (p.1 < degreeNat p.2.1 v))
      encIn (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hV ?_
    have hdu := computableInPolyTime_degreeNat.comp
      ((hG.comp (fst encIn encNat)).prod (snd encIn encNat))
    have heq : ComputableInPolyTime
        (fun q : (ℕ × (Graph × ℕ × Bool)) × ℕ => decide (degreeNat q.1.2.1 q.2 = q.1.1))
        (encPair encIn encNat) encBool :=
      (ComputableInPolyTime.unary_beq hdu (hd.comp (fst encIn encNat))).of_enc_eq fun q => by
        apply congrArg encBool; rw [Bool.eq_iff_iff]; simp
    have hnb := computableInPolyTime_neighborsList.comp
      ((hG.comp (fst encIn encNat)).prod (snd encIn encNat))
    have hany : ComputableInPolyTime
        (fun q : (ℕ × (Graph × ℕ × Bool)) × ℕ =>
          (neighborsList q.1.2.1 q.2).any fun v => decide (q.1.1 < degreeNat q.1.2.1 v))
        (encPair encIn encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput hnb ?_
      have hd1 := ComputableInPolyTime.unary_to_binary.comp
        (hd.comp ((fst encIn encNat).comp (fst (encPair encIn encNat) encNat)))
      have hdv := ComputableInPolyTime.unary_to_binary.comp
        (computableInPolyTime_degreeNat.comp
          ((hG.comp ((fst encIn encNat).comp (fst (encPair encIn encNat) encNat))).prod
            (snd (encPair encIn encNat) encNat)))
      exact (ComputableInPolyTime.binary_lt' hd1 hdv).of_enc_eq fun _ => by
        apply congrArg encBool; dsimp only [Function.comp_apply]
    exact (bool_and.comp (heq.prod hany)).of_enc_eq fun _ => by
      apply congrArg encBool; dsimp only [Function.comp_apply]
  have hmatch := ComputableInPolyTime.optionElimWithInput
    (body := fun p u => ucedStepSome (p, u)) hfind hkeep computableInPolyTime_ucedStepSome
  have hres := (bool_not.comp hok).ite hfail (hc1.ite hfail (hc2.ite hfail (hc3.ite hfail hmatch)))
  refine hres.of_enc_eq fun p => ?_
  apply congrArg encSt
  dsimp only [Function.comp_apply]
  rw [ucedStep_def]
  dsimp only
  by_cases h0 : (!p.2.2.2) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (p.2.1.vertices.any fun v =>
        decide (degreeNat p.2.1 v < p.1) || decide (p.1 + p.2.2.1 < degreeNat p.2.1 v)) = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : decide (2 * p.2.2.1 < nonDegCount p.2.1 p.1) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (p.2.1.vertices.any fun u =>
            decide (degreeNat p.2.1 u = p.1) &&
              !isCliqueList p.2.1 (u :: neighborsList p.2.1 u)) = true
        · simp only [h3, ↓reduceIte]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          cases (p.2.1.vertices.find? fun u =>
            decide (degreeNat p.2.1 u = p.1) &&
              (neighborsList p.2.1 u).any fun v => decide (p.1 < degreeNat p.2.1 v)) with
          | none => rfl
          | some u => dsimp only [Option.elim, ucedStepSome]

private def ucedPost (r : ℕ × (Graph × ℕ × Bool)) : Graph × ℕ :=
  let d := r.1
  let G₁ := r.2.1
  let k₁ := r.2.2.1
  let ok := r.2.2.2
  if !ok then (graphP3, 0)
  else if decide (2 * k₁ ≤ d) then (graphK2, 0)
  else
    let reps := G₁.vertices.filter fun u =>
      decide (degreeNat G₁ u = d) && (neighborsList G₁ u).all fun v => decide (u < v)
    let xcnt := (2 * k₁) / (d + 1) + 1
    let keptReps := reps.take xcnt
    let keptVerts := G₁.vertices.filter fun v =>
      decide (degreeNat G₁ v ≠ d) ||
        keptReps.any fun r => decide (v = r) || G₁.adjBool r v
    (inducedSubgraphList G₁ keptVerts, k₁)

private theorem computableInPolyTime_ucedPost :
    ComputableInPolyTime ucedPost
      (encPair encUnary (encPair encGraph (encPair encNat encBool))) encGraphParam := by
  let encSt := encPair encGraph (encPair encNat encBool)
  let encR := encPair encUnary encSt
  have hGv : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hdr : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ × Bool) => r.1) encR encUnary :=
    fst _ _
  have hdr_b : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ × Bool) => r.1) encR encNat :=
    ComputableInPolyTime.unary_to_binary.comp hdr
  have hG1 : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ × Bool) => r.2.1) encR encGraph :=
    (fst _ _).comp (snd _ _)
  have hk1 : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ × Bool) => r.2.2.1) encR encNat :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hok1 : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ × Bool) => r.2.2.2) encR encBool :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hV1 : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ × Bool) => r.2.1.vertices)
      encR (encList encNat) := hGv.comp hG1
  have h2k1 : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ × Bool) => 2 * r.2.2.1)
      encR encNat :=
    (ComputableInPolyTime.binary_add.comp (hk1.prod hk1)).of_enc_eq fun r => by
      dsimp only [Function.comp_apply]; congr 1; omega
  have hcond2 : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ × Bool) => decide (2 * r.2.2.1 ≤ r.1)) encR encBool :=
    ComputableInPolyTime.binary_le' h2k1 hdr_b
  have hreps : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ × Bool) =>
        r.2.1.vertices.filter fun u =>
          decide (degreeNat r.2.1 u = r.1) &&
            (neighborsList r.2.1 u).all fun v => decide (u < v))
      encR (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV1 ?_
    have hdu : ComputableInPolyTime
        (fun s : (ℕ × (Graph × ℕ × Bool)) × ℕ => degreeNat s.1.2.1 s.2)
        (encPair encR encNat) encUnary :=
      computableInPolyTime_degreeNat.comp ((hG1.comp (fst encR encNat)).prod (snd encR encNat))
    have heq : ComputableInPolyTime
        (fun s : (ℕ × (Graph × ℕ × Bool)) × ℕ => decide (degreeNat s.1.2.1 s.2 = s.1.1))
        (encPair encR encNat) encBool :=
      (ComputableInPolyTime.unary_beq hdu (hdr.comp (fst encR encNat))).of_enc_eq fun s => by
        apply congrArg encBool; rw [Bool.eq_iff_iff]; simp
    have hnb : ComputableInPolyTime
        (fun s : (ℕ × (Graph × ℕ × Bool)) × ℕ => neighborsList s.1.2.1 s.2)
        (encPair encR encNat) (encList encNat) :=
      computableInPolyTime_neighborsList.comp ((hG1.comp (fst encR encNat)).prod (snd encR encNat))
    have hall : ComputableInPolyTime
        (fun s : (ℕ × (Graph × ℕ × Bool)) × ℕ =>
          (neighborsList s.1.2.1 s.2).all fun v => decide (s.2 < v))
        (encPair encR encNat) encBool := by
      refine allWithInput hnb ?_
      polytime
    exact bool_and.comp (heq.prod hall)
  have hxcnt_b : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ × Bool) => (2 * r.2.2.1) / (r.1 + 1) + 1)
      encR encNat := by
    have hd1_b : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ × Bool) => r.1 + 1)
        encR encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_succ.comp hdr)
    have hdiv : ComputableInPolyTime
        (fun r : ℕ × (Graph × ℕ × Bool) => (2 * r.2.2.1) / (r.1 + 1)) encR encNat :=
      ComputableInPolyTime.binary_div.comp (h2k1.prod hd1_b)
    exact ComputableInPolyTime.binary_add.comp (hdiv.prod (const 1))
  have hreps_len : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ × Bool) =>
        (r.2.1.vertices.filter fun u =>
          decide (degreeNat r.2.1 u = r.1) &&
            (neighborsList r.2.1 u).all fun v => decide (u < v)).length)
      encR encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp hreps
  have htake_cnt : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ × Bool) =>
        min ((2 * r.2.2.1) / (r.1 + 1) + 1)
          (r.2.1.vertices.filter fun u =>
            decide (degreeNat r.2.1 u = r.1) &&
              (neighborsList r.2.1 u).all fun v => decide (u < v)).length)
      encR encUnary :=
    (ComputableInPolyTime.binary_min_unary' hreps_len hxcnt_b).of_enc_eq fun r => by
      congr 1; exact Nat.min_comm _ _
  have hkeptReps : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ × Bool) =>
        (r.2.1.vertices.filter fun u =>
          decide (degreeNat r.2.1 u = r.1) &&
            (neighborsList r.2.1 u).all fun v => decide (u < v)).take
          ((2 * r.2.2.1) / (r.1 + 1) + 1))
      encR (encList encNat) := by
    refine (ComputableInPolyTime.listTakeWithInput hreps htake_cnt).of_enc_eq fun r => ?_
    congr 1
    set l := r.2.1.vertices.filter fun u =>
      decide (degreeNat r.2.1 u = r.1) && (neighborsList r.2.1 u).all fun v => decide (u < v)
    set m := (2 * r.2.2.1) / (r.1 + 1) + 1
    by_cases h : m ≤ l.length
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (Nat.le_of_not_ge h), List.take_length,
        List.take_of_length_le (Nat.le_of_not_ge h)]
  have hkeptVerts : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ × Bool) =>
        let reps := r.2.1.vertices.filter fun u =>
          decide (degreeNat r.2.1 u = r.1) &&
            (neighborsList r.2.1 u).all fun v => decide (u < v)
        let keptReps := reps.take ((2 * r.2.2.1) / (r.1 + 1) + 1)
        r.2.1.vertices.filter fun v =>
          decide (degreeNat r.2.1 v ≠ r.1) ||
            keptReps.any fun rep => decide (v = rep) || r.2.1.adjBool rep v)
      encR (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV1 ?_
    have hdv : ComputableInPolyTime
        (fun s : (ℕ × (Graph × ℕ × Bool)) × ℕ => degreeNat s.1.2.1 s.2)
        (encPair encR encNat) encUnary :=
      computableInPolyTime_degreeNat.comp ((hG1.comp (fst encR encNat)).prod (snd encR encNat))
    have hne : ComputableInPolyTime
        (fun s : (ℕ × (Graph × ℕ × Bool)) × ℕ => decide (degreeNat s.1.2.1 s.2 ≠ s.1.1))
        (encPair encR encNat) encBool :=
      (bool_not.comp (ComputableInPolyTime.unary_beq hdv (hdr.comp (fst encR encNat)))).of_enc_eq
        fun s => by apply congrArg encBool; rw [Bool.eq_iff_iff]; simp
    have hany : ComputableInPolyTime
        (fun s : (ℕ × (Graph × ℕ × Bool)) × ℕ =>
          ((s.1.2.1.vertices.filter fun u =>
            decide (degreeNat s.1.2.1 u = s.1.1) &&
              (neighborsList s.1.2.1 u).all fun v => decide (u < v)).take
            ((2 * s.1.2.2.1) / (s.1.1 + 1) + 1)).any fun rep =>
            decide (s.2 = rep) || s.1.2.1.adjBool rep s.2)
        (encPair encR encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput (hkeptReps.comp (fst encR encNat)) ?_
      have heq : ComputableInPolyTime
          (fun t : ((ℕ × (Graph × ℕ × Bool)) × ℕ) × ℕ => decide (t.1.2 = t.2))
          (encPair (encPair encR encNat) encNat) encBool := by polytime
      have hadj := Graph.computableInPolyTime_adjBool_comp
        (hG1.comp ((fst _ _).comp (fst _ _))) (snd _ _) ((snd _ _).comp (fst _ _))
      exact bool_or.comp (heq.prod hadj)
    exact bool_or.comp (hne.prod hany)
  have hout := (computableInPolyTime_inducedSubgraphList.comp (hG1.prod hkeptVerts)).prod hk1
  exact ((bool_not.comp hok1).ite (const (graphP3, 0))
    (hcond2.ite (const (graphK2, 0)) hout)).of_enc_eq fun r => by
    apply congrArg encGraphParam; unfold ucedPost; rfl

private def ucedSomeMv (q : (Graph × ℕ) × ℕ) : Graph × ℕ :=
  let G₀ := normalizeGraph q.1.1
  let d := degreeNat G₀ q.2
  ucedPost (d, (ucedStep d)^[G₀.vertices.length + 1] (G₀, q.1.2, true))

private theorem computableInPolyTime_ucedSomeMv :
    ComputableInPolyTime ucedSomeMv (encPair encGraphParam encNat) encGraphParam := by
  let encQ := encPair encGraphParam encNat
  let encSt := encPair encGraph (encPair encNat encBool)
  have hGv : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hG0q := computableInPolyTime_normalizeGraph.comp
    ((fst encGraph encNat).comp (fst encGraphParam encNat))
  have hkq := (snd encGraph encNat).comp (fst encGraphParam encNat)
  have hdq := computableInPolyTime_degreeNat.comp (hG0q.prod (snd encGraphParam encNat))
  have hcntq := ComputableInPolyTime.unary_succ.comp
    ((ComputableInPolyTime.length (enc := encNat)).comp (hGv.comp hG0q))
  have htrue : ComputableInPolyTime (fun _ : (Graph × ℕ) × ℕ => true) encQ encBool := const true
  have hinitq := hG0q.prod (hkq.prod htrue)
  have hiter_poly :=
    (ComputableInPolyTime.iterateWith_spec hdq hcntq hinitq computableInPolyTime_ucedStep
      (fun q _ st => IsCanonicalGraph st.1 ∧
        (encSt st).length ≤ (encSt (normalizeGraph q.1.1, q.1.2, true)).length)
      (fun q => ⟨isCanonicalGraph_normalizeGraph q.1.1, le_rfl⟩)
      (fun q _ st _ hst => by
        have hp := ucedStep_preserves (d := degreeNat (normalizeGraph q.1.1) q.2)
          (G := st.1) (k' := st.2.1) (ok := st.2.2) hst.1
        exact ⟨hp.1, hp.2.2.2.1.trans hst.2⟩)
      hinitq.polyBounded_length
      (fun _ _ _ _ h => h.2)).1
  refine (computableInPolyTime_ucedPost.comp (hdq.prod hiter_poly)).of_enc_eq fun q => ?_
  apply congrArg encGraphParam
  dsimp only [Function.comp_apply, ucedSomeMv]

/-- Polynomial-time computability of `ucedKernelRaw`. -/
theorem computableInPolyTime_ucedKernelRaw :
    ComputableInPolyTime ucedKernelRaw encGraphParam encGraphParam := by
  have hGv : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hG0 : ComputableInPolyTime (fun x : Graph × ℕ => normalizeGraph x.1)
      encGraphParam encGraph := computableInPolyTime_normalizeGraph.comp (fst encGraph encNat)
  have hk : ComputableInPolyTime (fun x : Graph × ℕ => x.2) encGraphParam encNat :=
    snd encGraph encNat
  have hV0 := hGv.comp hG0
  have hn_b := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encNat)).comp hV0)
  have hk0 : ComputableInPolyTime (fun x : Graph × ℕ => x.2 == 0) encGraphParam encBool := by
    polytime
  have hK0 : ComputableInPolyTime (fun _ : Graph × ℕ => (graphK0, 0))
      encGraphParam encGraphParam := const (graphK0, 0)
  have hP3 : ComputableInPolyTime (fun _ : Graph × ℕ => (graphP3, 0))
      encGraphParam encGraphParam := const (graphP3, 0)
  have hb0 := (computableInPolyTime_isUniformClusterBool.comp hG0).ite hK0 hP3
  have h4k : ComputableInPolyTime (fun x : Graph × ℕ => 4 * x.2) encGraphParam encNat := by
    polytime
  have hnle := ComputableInPolyTime.binary_le' hn_b h4k
  have hmv := computableInPolyTime_findMajorityVertex.comp (hG0.prod hk)
  have hmatch_mv := ComputableInPolyTime.optionElimWithInput
    (body := fun x v => ucedSomeMv (x, v)) hmv hP3 computableInPolyTime_ucedSomeMv
  have hG0k := hG0.prod hk
  have hraw := hk0.ite hb0 (hnle.ite hG0k hmatch_mv)
  refine hraw.of_enc_eq fun x => ?_
  apply congrArg encGraphParam
  dsimp only [Function.comp_apply]
  rw [ucedKernelRaw_def]
  dsimp only
  by_cases h0 : (x.2 == 0) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : decide ((normalizeGraph x.1).vertices.length ≤ 4 * x.2) = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases findMajorityVertex (normalizeGraph x.1) x.2 with
      | none => rfl
      | some v₀ =>
        dsimp only [Option.elim, ucedSomeMv, ucedPost]

/-- **Theorem `\ref{kernel-UCED}`**: Uniform Cluster Edge Deletion (`UCED`) parameterized by
solution size `k` admits a polynomial-time kernelization returning an equivalent instance with at
most `6k` vertices (for every `k ≥ 1`) and parameter `k' ≤ k`, together with a polynomial-size
`IsKernelization` certificate. -/
theorem uced_linear_vertex_kernel :
    IsKernelization encGraphParam Prod.snd UCED ucedKernel
      (fun k => 32 * (6 * k + 4) ^ 3 + k + 2) ∧
    (∀ x, (ucedKernel x).2 ≤ x.2) ∧
    (∀ x, 1 ≤ x.2 → (ucedKernel x).1.distinctVertices.length ≤ 6 * x.2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hk := isKernelization_of_vertex_kernel (A := UCED) (K := ucedKernelRaw)
      (vbound := fun k => 6 * k + 3)
      UCED_iso_invariant computableInPolyTime_ucedKernelRaw
      (fun x => (ucedKernelRaw_spec x).1)
      (fun x => (ucedKernelRaw_spec x).2.1)
      (fun x => (ucedKernelRaw_spec x).2.2.2)
    have hfn : (fun k => 32 * (6 * k + 3 + 1) ^ 3 + k + 2) =
        (fun k => 32 * (6 * k + 4) ^ 3 + k + 2) := by
      ext k; ring
    rw [hfn] at hk
    exact hk
  · intro x; exact (ucedKernelRaw_spec x).2.1
  · intro x hx
    change (normalizeGraph (ucedKernelRaw x).1).distinctVertices.length ≤ 6 * x.2
    rw [normalizeGraph_distinctVertices_length]
    exact (ucedKernelRaw_spec x).2.2.1 hx

/-- Corollary: `UCED` parameterized by solution size admits a polynomial kernel
(`Cslib.Complexity.HasPolyKernel`). -/
theorem uced_hasPolyKernel : HasPolyKernel encGraphParam Prod.snd UCED := by
  refine ⟨ucedKernel, fun k => 32 * (6 * k + 4) ^ 3 + k + 2, ?_, uced_linear_vertex_kernel.1⟩
  refine ⟨4, Filter.eventually_atTop.mpr ⟨12000, fun k hk => ?_⟩⟩
  have h1 : 6 * k + 4 ≤ 7 * k := by omega
  have h2 : (6 * k + 4) ^ 3 ≤ (7 * k) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 : (7 * k) ^ 3 = 343 * k ^ 3 := by ring
  have h4 : k + 2 ≤ 8 * k ^ 3 := by nlinarith
  have h5 : k ^ 4 = k * k ^ 3 := by ring
  nlinarith

end Papers.arxiv_2404_10023
